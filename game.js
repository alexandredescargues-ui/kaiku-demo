'use strict';
const P=typeof module!=='undefined'?require('./pattern.js'):window.KaikuPattern;
const {SEED,readHash,makeHash,isSound,trimHit,encodeClip,decodeClip,autoBar,RATE}=P, SPACING=60/96/2;
const BEAT=SPACING*2, PRE=.18, POST=.29, VOICE_LOOKAHEAD=.14;
const NAMES=['Pulse','Wood','Glass','Sub','Rim','Hat','Warm chord','Pluck','Metal'];
function prepareSample(pcm,rate,preserveStart=false){
 let peak=0;for(let i=0;i<pcm.length;i++)peak=Math.max(peak,Math.abs(pcm[i]));
 if(pcm.length<rate*.07||peak<.004)return null;
 const threshold=Math.max(.006,peak*.028), cap=Math.min(pcm.length-1,Math.floor(rate*.22));let start=0;
 if(!preserveStart)while(start<cap&&Math.abs(pcm[start])<threshold)start++;
 start=Math.max(0,start-Math.round(rate*.009));
 const front=Math.floor(rate*.003),end=Math.floor(rate*.018), data=pcm.slice(start),gain=Math.min(3,.83/peak);
 for(let i=0;i<data.length;i++)data[i]*=gain*Math.min(1,i/front,(data.length-1-i)/end);
 return data;
}
function alignTake(pcm,rate,zero,latency=0){
 const win=Math.max(1,Math.round(rate*.004));
 const bins=[];
 for(let i=0;i+win<=pcm.length;i+=win){
  let sum=0;for(let j=i;j<i+win;j++)sum+=pcm[j]*pcm[j];bins.push(Math.sqrt(sum/win));
 }
 const from=Math.max(1,Math.floor((zero-rate*.144)/win));
 const to=Math.min(bins.length-2,Math.ceil((zero+rate*.27)/win));
 const prior=bins.slice(0,Math.max(1,Math.floor(rate*.025/win))).sort((a,b)=>a-b);
 const baseline=prior[Math.floor(prior.length/2)]||0;
 let max=0;for(let i=from;i<=to;i++)max=Math.max(max,bins[i]);
 const gate=Math.max(.004,baseline*3.2,max*.065);
 let onset=null;
 for(let i=from;i<=to;i++){
  // A single short, strong tap qualifies; slower attacks need two adjacent bins.
  if(bins[i]>=gate && (bins[i+1]>=gate*.63 || bins[i]>=gate*2.7)){
   onset=i*win;
   const limit=Math.max(0,onset-win);
   while(onset>limit && Math.abs(pcm[onset])>Math.max(.0015,gate*.35))onset--;
   break;
  }
 }
 const estimate=Math.min(.14,Math.max(0,latency));
 const start=Math.max(0,onset===null?zero+Math.round(estimate*rate):onset-Math.round(.002*rate));
 const data=prepareSample(pcm.subarray(start,Math.min(pcm.length,start+Math.round(BEAT*4*rate))),rate,true);
 return {data,onset,shiftMs:Math.round((start-zero)*1000/rate)};
}
if(typeof module!=='undefined')module.exports={prepareSample,alignTake,parsePostcard};
if(typeof document!=='undefined')openCard();
function openCard(){
 const imported=new URLSearchParams(location.hash.slice(1)).get('open');
 if(imported&&/^[a-z0-9-]{34,40}$/.test(imported)){
  try{
   const card=parsePostcard(sessionStorage.getItem('kaiku-local-card:'+imported));
   boot(card.pattern,card.note,imported);return;
  }catch{boot('','','');document.getElementById('status').textContent='Open the .kaiku file again to listen in this tab.';return;}
 }
 boot(location.hash,'',location.hash);
}
function parsePostcard(raw){
 if(!raw||raw.length>13800)throw Error('Invalid postcard');
 const card=JSON.parse(raw);
 if(card.kind!=='kaiku-postcard'||card.version!==1||typeof card.note!=='string'||card.note.length>280||typeof card.pattern!=='string'||!card.pattern.startsWith('#k=')||readHash(card.pattern).invalid)throw Error('Invalid postcard');
 return card;
}
function voiceEncode(data){
 const pcm=new Int16Array(data.length);
 for(let i=0;i<data.length;i++)pcm[i]=Math.round(Math.max(-1,Math.min(1,data[i]))*32767);
 const bytes=new Uint8Array(pcm.buffer);let binary='';
 for(let i=0;i<bytes.length;i+=12000)binary+=String.fromCharCode(...bytes.subarray(i,i+12000));
 return btoa(binary);
}
function voiceDecode(b64,rate){
 if(!b64||b64.length>1300000||rate<8000||rate>192000)return null;
 const pcm=new Int16Array(Uint8Array.from(atob(b64),c=>c.charCodeAt(0)).buffer);
 return {bytes:b64,rate,data:Float32Array.from(pcm,n=>n/32767)};
}
function boot(pattern='',noteFromFriend='',cardKey=''){
 const id=s=>document.getElementById(s);
 const $=Object.fromEntries(['grid','kits','cardlabel','cardtitle','cardhint','simpleActions','simpleRec','simpleStatus','example','playarea','marks','shapes','barA','barB','includeWrap','includeHits','title','intro','step','eyebrow','boardtitle','hint','legend','play','loop','clear','mainaction','demo','restart','status','sharebox','shareurl','sharing','shareNote','copyMessage','messageText','incomingNote','draftStatus','openFile','cardFile','mic','micstatus','countin','timing','offset','nudge','earlier','later','resetTiming','record','audition','remove'].map(k=>[k,id(k)]));
 let {mode,first,answer,p1,p2,s1,s2,invalid}=readHash(pattern);
 if(mode==='new')first=[0,0];
 let feel=0, exampleN=0;
 let loop=false, timer=null, gen=0, ctx,bus,noise, vis=new Set(),nodes=new Set(),buttons=[],kits=[],voice=[0,0],bar=0,playStep=-1,sample=null,timingOffset=0,capture=null,captureID=0,recState='idle',worklet;
 const announce=s=>{$.status.textContent=s;};
 const micMsg=s=>{$.micstatus.textContent=s;};
 const view=()=>mode==='demo'||mode==='return';
 const own=()=>mode==='reply'?s2:s1;
 const hasSound=()=>isSound(first)||isSound(answer)||(Boolean(storedVoice)&&isSound(voice));
 const hasOwnHits=()=>own().some((c,row)=>c&&(mode==='reply'?answer:first).some(pattern=>pattern&(255<<(8*row))));
 let storedVoice=null, lastDraft='', shareData=null, sharingNow=false, revision=0;
 const prefix='kaiku-draft-v1:', key=prefix+(mode==='reply'?'reply:'+cardKey:'home');
 const validMask=(a,max)=>Array.isArray(a)&&a.length===2&&a.every(n=>Number.isInteger(n)&&n>=0&&n<=max);
 function restoreDraft(){
  if(view())return;
  try{
   const raw=localStorage.getItem(key);if(!raw)return;
   const d=JSON.parse(raw);
   if(!validMask(d.bars,0xffffff)||d.presets?.length!==3||!d.presets.every(n=>Number.isInteger(n)&&n>=0&&n<=8)||d.hits?.length!==3||!validMask(d.voice,255))return;
   const decoded=d.hits.map(c=>{if(c)decodeClip(c);return c||null;});
   const restored=d.vox?voiceDecode(d.vox,d.rate):null;
   if(mode==='reply'){answer=d.bars;p2=d.presets;s2=decoded;}else{first=d.bars;p1=d.presets;s1=decoded;}
   voice=d.voice;storedVoice=restored;
   timingOffset=Math.min(100,Math.max(-100,Number(d.offset)||0));
   feel=[0,1,2].includes(d.feel)?d.feel:0;exampleN=d.bars.some(Boolean)?1:0;
   $.shareNote.value=typeof d.note==='string'?d.note.slice(0,280):'';
   lastDraft=raw;$.draftStatus.textContent='Draft restored from this browser.';
  }catch{}
 }
 function persist(){
  if(view())return;
  try{
   const draft=JSON.stringify({bars:mode==='reply'?answer:first,presets:mode==='reply'?p2:p1,hits:own(),voice,vox:storedVoice?.bytes,rate:storedVoice?.rate,offset:timingOffset,feel,note:$.shareNote.value});
   if(draft===lastDraft||(!lastDraft&&!isSound(mode==='reply'?answer:first)&&!storedVoice&&!own().some(Boolean)&&!$.shareNote.value))return;
   localStorage.setItem(key,draft);lastDraft=draft;$.draftStatus.textContent='Draft saved in this browser.';
  }catch{$.draftStatus.textContent='This browser could not save the draft. Keep this tab open.';}
 }
 restoreDraft();
 if(noteFromFriend){$.incomingNote.textContent=noteFromFriend;$.incomingNote.hidden=false;}
 const kitstatus=document.createElement('p');kitstatus.className='kitstatus';kitstatus.setAttribute('role','status');$.kits.after(kitstatus);
 const kitMsg=s=>{kitstatus.textContent=s;};
 const clips=new Map();
 function instrument(preset,clip,at,level){
  if(!clip){note(preset,at,level);return;}
  let audio=clips.get(clip);
  if(!audio){const data=decodeClip(clip);audio=ctx.createBuffer(1,data.length,RATE);audio.copyToChannel(data,0);if(clips.size>=16)clips.delete(clips.keys().next().value);clips.set(clip,audio);}
  const src=ctx.createBufferSource(),g=ctx.createGain();src.buffer=audio;g.gain.value=.78*level;g.connect(bus);tracked(src,g,at,audio.duration+.006);
 }
 function hearLane(i){sound().then(()=>instrument((mode==='reply'?p2:p1)[i],own()[i],ctx.currentTime,.83)).catch(()=>kitMsg('Could not preview the sound.'));}
 function hideShare(){revision++;shareData=null;$.sharebox.hidden=true;$.messageText.hidden=true;announce('');}
 for(let i=0;i<3;i++){
  const label=document.createElement('div'),select=document.createElement('select'),name=document.createElement('span');
  label.className='kit';name.textContent='Lane '+(i+1);select.setAttribute('aria-label','Built-in sound, lane '+(i+1));
  NAMES.forEach((s,j)=>{const o=document.createElement('option');o.textContent=s;o.value=j;select.append(o);});
  select.addEventListener('change',()=>{(mode==='reply'?p2:p1)[i]=Number(select.value);hideShare();render();if(timer===null&&recState==='idle')sound().then(()=>note(Number(select.value),ctx.currentTime,.63)).catch(()=>{});});
  const rec=document.createElement('button');rec.type='button';rec.className='secondary hit';rec.addEventListener('click',()=>record(i));
  const actions=document.createElement('div');actions.className='hitactions';
  const listen=document.createElement('button'),remove=document.createElement('button');
  for(const [b,t] of [[listen,'Play'],[remove,'Remove']]){b.type='button';b.className='plain';b.textContent=t;b.setAttribute('aria-label',t+' recorded hit, lane '+(i+1));actions.append(b);}
  listen.addEventListener('click',()=>{if(recState==='idle')hearLane(i);});
  remove.addEventListener('click',()=>{if(recState!=='idle')return;own()[i]=null;kitMsg('Lane '+(i+1)+' is back to its built-in sound.');hideShare();render();});
  label.append(name,select,rec,actions);$.kits.append(label);kits.push({select,rec,actions,listen,remove});
 }
 const counts=[];
 for(let col=0;col<8;col++){const n=document.createElement('span');n.className='count';n.setAttribute('aria-hidden','true');$.grid.append(n);counts.push(n);}
 for(const [i,b] of [$.barA,$.barB].entries())b.addEventListener('click',()=>{bar=i;render();});
 for(let k=0;k<32;k++){
  const b=document.createElement('button'),row=Math.floor(k/8);b.className='cell';b.type='button';b.dataset.row=row;
  b.addEventListener('click',()=>{
   if(row===3){if(!storedVoice||recState!=='idle')return;voice[bar]^=1<<(k%8);if(timer===null&&voice[bar]&(1<<(k%8)))sound().then(()=>voiceNote(ctx.currentTime)).catch(()=>{});}
   else{
    if(view())return;
    if(mode==='new')first[bar]^=1<<k;else answer[bar]^=1<<k;
    if(timer===null&&recState==='idle'&&((mode==='new'?first:answer)[bar]&(1<<k)))hearLane(row);
   }
   hideShare();render();
  });
  buttons.push(b);$.grid.append(b);
 }
 const FEELS=[
  [[0x11,0x11],[0x44,0x44],[0x28,0x88]],
  [[0x49,0x25],[0x84,0x52],[0x22,0x88]],
  [[0x01,0x10],[0x08,0x40],[0x20,0x04]]
 ];
 const targetPattern=()=>mode==='reply'?answer:first;
 const laneUsed=(bars,lane)=>bars.some(p=>Boolean(p&(255<<(8*lane))));
 const layers=()=>[0,1,2].filter(lane=>laneUsed(targetPattern(),lane));
 const nextLane=()=>[0,1,2].find(i=>!laneUsed(targetPattern(),i)&&!own()[i]);
 function groove(lane){
  const shift=8*lane, bars=targetPattern(), grooveBits=FEELS[feel][lane];
  for(let i=0;i<2;i++)bars[i]=(bars[i]&~(255<<shift))|(grooveBits[i]<<shift);
 }
 const feels=[...$.shapes.querySelectorAll('button')];
 function simpleView(){
  const v=view(), used=layers(), canAdd=nextLane()!==undefined, reply=mode==='reply', making=!v;
  const heard=hasSound();
  $.play.hidden=!heard;$.loop.hidden=!heard;$.playarea.hidden=!heard;
  $.simpleActions.hidden=!making||(!canAdd&&recState==='idle');
  $.simpleRec.disabled=(recState!=='idle'&&!(capture?.simple&&recState==='recording'));
  $.simpleRec.dataset.live=String(Boolean(capture?.simple&&recState==='recording'));
  $.simpleRec.lastChild.textContent=capture?.simple&&recState==='recording'?' Finish sound':capture?.simple?' Getting the mic…':used.length?' Add another sound':' Record a sound';
  $.example.textContent=used.length?'Add a ready-made sound':'Try one without a mic';
  $.example.disabled=recState!=='idle';
  $.shapes.hidden=v||!used.length;
  feels.forEach((b,i)=>{b.setAttribute('aria-pressed',String(feel===i));b.disabled=recState!=='idle';});
  $.sharing.hidden=v||!used.length;
  const key=v?'LISTEN TO THE REPLY':reply?'ADD SOMETHING OF YOURS':used.length?'YOUR SOUND POSTCARD':'START WITH ONE SOUND';
  $.cardlabel.textContent=key;
  $.cardtitle.textContent=v?'Two sounds met.':reply&&!used.length?'What would you add?':used.length?'Listen to what you made.':'What’s within reach?';
  $.cardhint.textContent=v?'Hear how the two layers fit together.':reply&&!used.length?'Listen to their sound, then tap a mug, snap your fingers or shake your keys.':used.length?'Change the feel, add another sound, or send it as it is.':'Tap a mug, snap your fingers, shake your keys. KAIKU puts it into a rhythm for you.';
  const tags=[];
  const describe=(pattern,kits,samples,side)=>{
   for(let i=0;i<3;i++)if(laneUsed(pattern,i)){
    const chip=document.createElement('span');chip.className=samples[i]?'personal':side==='answer'?'answer':'';
    chip.textContent=samples[i]?(side==='friend'?'Their recorded sound':side==='answer'&&v?'Reply sound':'Your recorded sound')+' '+(i+1):NAMES[kits[i]];
    tags.push(chip);
   }
  };
  describe(first,p1,s1,reply||mode==='return'?'friend':'own');
  describe(answer,p2,s2,'answer');
  if(storedVoice&&isSound(voice)){const chip=document.createElement('span');chip.className='personal';chip.textContent='Voice loop';tags.push(chip);}
  $.marks.replaceChildren(...tags);
 }
 function render(){
  const v=view();
  counts.forEach((x,i)=>x.textContent=String(bar*8+i+1).padStart(2,'0'));
  [$.barA,$.barB].forEach((b,i)=>b.setAttribute('aria-pressed',String(i===bar)));
  kits.forEach(({select,rec,actions,listen,remove},i)=>{
   const custom=own()[i], active=capture?.lane===i;
   select.value=(mode==='reply'?p2:p1)[i];select.disabled=v||Boolean(custom);
   select.title=custom?'Remove your recorded hit to use the built-in sound again.':'';
   rec.hidden=v;rec.disabled=(recState!=='idle'&&!(active&&recState==='recording'));
   rec.textContent=active?(recState==='recording'?'■ Finish hit':'Getting mic…'):(custom?'Re-record hit':'● Record hit');
   rec.dataset.active=String(active);
   rec.setAttribute('aria-label',rec.textContent+', lane '+(i+1));
   actions.hidden=v||!custom;listen.disabled=remove.disabled=recState!=='idle';
  });
  $.includeWrap.hidden=v||!hasOwnHits();
  if($.includeWrap.hidden)$.includeHits.checked=false;
  showPlayhead();
  buttons.forEach((b,k)=>{
   const row=k>>3,a=Number(row<3&&Boolean(first[bar]&(1<<k))),c=Number(row<3&&Boolean(answer[bar]&(1<<k))),m=Number(row===3&&Boolean(voice[bar]&(1<<(k%8))));
   b.dataset.first=a;b.dataset.answer=c;b.dataset.voice=m;b.disabled=row===3?!storedVoice||recState!=='idle':v;
   b.setAttribute('aria-label',(row===3?'Voice':own()[row]?'Recorded hit':NAMES[(mode==='reply'?p2:p1)[row]])+', lane '+(row+1)+', step '+(bar*8+k%8+1));
   b.setAttribute('aria-pressed',String(Boolean(row===3?m:mode==='reply'?c:v?(a||c):a)));
  });
  $.legend.hidden=mode==='new'; $.clear.hidden=v;$.demo.hidden=mode!=='new';$.restart.hidden=mode==='new';$.mainaction.hidden=v;
  $.mainaction.disabled=sharingNow||(mode==='new'?!isSound(first):!isSound(answer));
  if(mode==='reply'){
   $.eyebrow.textContent='02 / ANSWER A SOUND';$.title.textContent='Someone left you a rhythm.';$.intro.textContent='Listen to theirs. Then add a little of yourself.';$.boardtitle.textContent='Add your answer';
   $.hint.textContent='Green is theirs. Tap any dot to add your gold layer.';$.mainaction.firstChild.textContent='Download reply postcard ';
  }else if(v){
   $.eyebrow.textContent=mode==='demo'?'DEMO / AUTOMATIC REPLY':'03 / THE RETURN';$.title.textContent=mode==='demo'?'Hear an automatic reply.':'Your rhythm came back.';
   $.intro.textContent=mode==='demo'?'This reply was made by the game, not another person.':'Two people. One rhythm that neither made alone.';
   $.step.textContent='TWO LAYERS';$.boardtitle.textContent='Hear them together';$.hint.textContent='Green is the first sound. Gold is the answer.';
  }
  $.record.textContent=recState==='recording'?'■ Stop recording':recState==='counting'?'× Cancel count-in':recState==='pending'?'Waiting for mic…':'● Record';
  $.record.disabled=recState==='pending'||recState==='ending'||Number.isInteger(capture?.lane);
  $.record.dataset.active=Number(recState==='recording'||recState==='counting');
  $.countin.hidden=recState!=='counting';$.audition.disabled=!storedVoice||recState!=='idle';$.remove.disabled=$.audition.disabled;$.timing.hidden=!storedVoice;
  simpleView();
  refreshTransport();persist();
 }
 function applyNudge(ms){
  timingOffset=Math.min(100,Math.max(-100,ms));$.nudge.value=timingOffset;
  const msg=timingOffset===0?'On beat':Math.abs(timingOffset)+' ms '+(timingOffset<0?'earlier':'later');
  $.offset.textContent=msg;$.nudge.setAttribute('aria-valuetext',msg);persist();
 }
 function refreshTransport(){
  $.play.textContent=timer!==null?'■  Stop':view()?'▶  Play both':mode==='reply'&&!isSound(answer)?'▶  Hear their sound':'▶  Listen';$.play.disabled=!hasSound()||recState!=='idle';
  $.loop.setAttribute('aria-pressed',String(loop));$.loop.textContent=loop?'↻ Loop on':'↻ Loop';
 }
 async function sound(){
  if(!ctx){
   const AC=window.AudioContext||window.webkitAudioContext;if(!AC)throw Error('audio not supported');
   ctx=new AC({latencyHint:'interactive'});bus=ctx.createGain();bus.gain.value=.66;const limiter=ctx.createDynamicsCompressor();limiter.threshold.value=-16;limiter.ratio.value=8;bus.connect(limiter);limiter.connect(ctx.destination);
   noise=ctx.createBuffer(1,Math.ceil(ctx.sampleRate*.23),ctx.sampleRate);
   let seed=7281,b=noise.getChannelData(0);for(let i=0;i<b.length;i++){seed=(Math.imul(seed,1664525)+1013904223)|0;b[i]=seed/2147483648;}
  }
  if(ctx.state!=='running')await ctx.resume();
 }
 function amp(at,dur,volume,attack=.006){
  const g=ctx.createGain();g.gain.setValueAtTime(.0001,at);g.gain.exponentialRampToValueAtTime(volume,at+attack);
  g.gain.exponentialRampToValueAtTime(.0001,at+dur);g.connect(bus);return g;
 }
 function tracked(src,g,at,dur,next=g){nodes.add(src);src.connect(next);src.onended=()=>{nodes.delete(src);src.disconnect();if(next!==g)next.disconnect();g.disconnect();};src.start(at);src.stop(at+dur);}
 function note(kit,at,level){
  const dur=[.25,.12,.38,.35,.15,.09,.55,.31,.2][kit];
  if([1,4,5].includes(kit)){
   const src=ctx.createBufferSource(),f=ctx.createBiquadFilter();src.buffer=noise;f.type=kit===5?'highpass':'bandpass';f.frequency.value=kit===1?1500:kit===4?2350:6200;f.Q.value=kit===4?6:1.6;
   const g=amp(at,dur,(kit===5?.13:.31)*level);f.connect(g);tracked(src,g,at,dur+.012,f);return;
  }
  const freq=[103,0,392,73,0,0,196,293.66,623][kit];
  const tones=kit===6?[freq,freq*1.5,freq*2]:kit===8?[freq,997]:[freq];
  tones.forEach(f=>{
   const src=ctx.createOscillator(),g=amp(at,dur,([.48,0,.24,.38,0,0,.115,.23,.095][kit])*level,kit===6?.028:.006);
   src.type=[0,3].includes(kit)?'sine':kit===7?'triangle':kit===8?'square':'triangle';src.frequency.setValueAtTime(f,at);
   if([0,3].includes(kit))src.frequency.exponentialRampToValueAtTime(kit===0?47:38,at+.15);
   tracked(src,g,at,dur+.015);
  });
 }
 function voiceNote(at){
  if(!storedVoice)return;
  if(!sample){sample=ctx.createBuffer(1,storedVoice.data.length,storedVoice.rate);sample.copyToChannel(storedVoice.data,0);}
  const src=ctx.createBufferSource(),g=ctx.createGain();src.buffer=sample;g.gain.value=.63;g.connect(bus);tracked(src,g,at,sample.duration+.005);
 }
 function showPlayhead(){
  [$.barA,$.barB].forEach((b,i)=>b.dataset.playing=String(playStep>=0&&i===(playStep>>3)));
  buttons.forEach((b,k)=>b.classList.toggle('now',playStep>=0&&(playStep>>3)===bar&&(playStep%8)===k%8));
 }
 function stop(){
  gen++;if(timer!==null)clearTimeout(timer);timer=null;
  for(const t of vis)clearTimeout(t);vis.clear();
  for(const n of nodes){try{n.stop();}catch{}}
  document.body.classList.remove('playing');playStep=-1;showPlayhead();refreshTransport();
 }
 async function play(){
  if(timer!==null){stop();return;}
  if(!hasSound()||recState!=='idle')return;
  const run=++gen;try{await sound();}catch{announce('Could not start sound on this device.');return;}
  if(run!==gen)return;
  document.body.classList.add('playing');
  let step=0,next=ctx.currentTime+Math.max(.018, storedVoice&&isSound(voice)&&timingOffset<0 ? .010-timingOffset/1000 : 0),end=null;
  function tick(){
   if(run!==gen)return;
   const now=ctx.currentTime;
   // If the tab has stalled, do not fire a burst of missed beats.
   if(next<now-.13&&end===null){const missed=Math.ceil((now-next)/SPACING);step+=missed;next+=missed*SPACING;}
   while(end===null&&next<=now+VOICE_LOOKAHEAD){
    if(!loop&&step>=16){end=next+.20;break;}
    const cursor=step%16, which=cursor>>3,col=cursor%8,at=Math.max(next,now+.004);
    for(let row=0;row<3;row++){
     const bit=1<<(row*8+col),a=Boolean(first[which]&bit),b=Boolean(answer[which]&bit);
     if(a)instrument(p1[row],s1[row],at,a&&b?.67:.83);
     if(b&&(!a||p1[row]!==p2[row]||s1[row]!==s2[row]))instrument(p2[row],s2[row],at,a?.68:.88);
    }
    if(voice[which]&(1<<col))voiceNote(Math.max(now+.004,at+timingOffset/1000));
    const v=setTimeout(()=>{vis.delete(v);if(run===gen){playStep=cursor;showPlayhead();}},Math.max(0,(at-now)*1000));
    vis.add(v);step++;next+=SPACING;
   }
   if(end!==null&&now>=end){stop();return;}timer=setTimeout(tick,24);
  }
  tick();refreshTransport();
 }
 function stopTracks(stream){stream?.getTracks().forEach(t=>t.stop());}
 function dispose(c){
  if(!c)return;clearTimeout(c.guard);for(const t of c.countTimers??[])clearTimeout(t);for(const osc of c.clicks??[]){try{osc.stop();}catch{}}c.node?.port.close();for(const n of [c.source,c.node,c.mute]){try{n?.disconnect();}catch{}}stopTracks(c.stream);
 }
 function cancelMic(){
  if(recState==='idle')return;
  const lane=capture?.lane, simple=capture?.simple;captureID++;dispose(capture);capture=null;recState='idle';render();(simple?plainMsg:Number.isInteger(lane)?kitMsg:micMsg)('Recording cancelled.');
 }
 function finish(pcm,epoch){
  if(epoch!==captureID)return;
  const lane=capture?.lane, simple=capture?.simple, recordedBar=capture?.bar??bar;dispose(capture);capture=null;recState='idle';
  if(Number.isInteger(lane)){
   const hit=trimHit(pcm,ctx.sampleRate), say=simple?plainMsg:kitMsg;
   if(!hit){render();say('No clear sound. Try a snap or a tap closer to the mic.');return;}
   own()[lane]=encodeClip(hit,ctx.sampleRate);
   const target=mode==='reply'?answer:first;
   if(simple)groove(lane);else if(!(target[recordedBar]&(255<<(8*lane))))target[recordedBar]|=1<<(8*lane);
   hideShare();render();say(simple?'Got it. Press Listen to hear your sound in a rhythm.':'Lane '+(lane+1)+' now plays your hit. Tap the grid to move or repeat it.');return;
  }
  const aligned=alignTake(pcm,ctx.sampleRate,Math.round(PRE*ctx.sampleRate),(ctx.baseLatency||0)+(ctx.outputLatency||0));
  const data=aligned.data;
  if(!data){render();micMsg('No clear sound captured. Try speaking close to the mic.');return;}
  sample=null;storedVoice={bytes:voiceEncode(data),rate:ctx.sampleRate,data};if(!isSound(voice))voice[bar]=1;
  applyNudge(0);hideShare();render();micMsg(aligned.onset===null?'Recorded. Kept the count-in timing. Adjust if needed.':'First sound aligned to the beat. Use the timing slider to fine-tune.');
 }
 function cue(at,downbeat){
  const tone=ctx.createOscillator(),gain=amp(at,.056,downbeat?.32:.22,.004);
  tone.type='sine';tone.frequency.value=downbeat?1260:910;
  tracked(tone,gain,at,.067);
  return tone;
 }
 const plainMsg=s=>{$.simpleStatus.textContent=s;};
 async function record(lane=null,simple=false){
  const one=Number.isInteger(lane), say=simple?plainMsg:one?kitMsg:micMsg;
  if(one&&view())return;
  if(recState==='counting'&&!one){cancelMic();return;}
  if(recState==='recording'&&capture?.lane===lane){
   recState='ending';render();say('Finishing sample…');capture.node.port.postMessage('stop');stopTracks(capture.stream);
   return;
  }
  if(recState!=='idle')return;
  if(!navigator.mediaDevices?.getUserMedia||!window.AudioWorkletNode){say('Microphone recording is not available here. Open KAIKU in your phone browser.');return;}
  stop();const epoch=++captureID;capture={lane,bar,simple};recState='pending';render();say('Allow microphone access to record.');
  let stream=null;
  try{
   await sound();
   if(epoch!==captureID)return;
   stream=await navigator.mediaDevices.getUserMedia({audio:{channelCount:{ideal:1},echoCancellation:false,noiseSuppression:false,autoGainControl:false,latency:{ideal:.01}},video:false});
   if(epoch!==captureID||document.hidden){stopTracks(stream);return;}
   capture.stream=stream;
   worklet ||= ctx.audioWorklet.addModule('./voice-worklet.js?v=4').catch(e=>{worklet=null;throw e;});
   await worklet;if(epoch!==captureID)return;
   const firstClick=ctx.currentTime+.14;
   const startFrame=Math.round((one?ctx.currentTime+.03:firstClick+4*BEAT)*ctx.sampleRate),preFrames=one?0:Math.round(PRE*ctx.sampleRate);
   const maxFrames=preFrames+Math.round((one?2.3:4*BEAT+POST)*ctx.sampleRate);
   const source=ctx.createMediaStreamSource(stream),node=new AudioWorkletNode(ctx,'kaiku-capture',{processorOptions:{startFrame:startFrame-preFrames,beatFrame:startFrame,maxFrames}}),mute=ctx.createGain();
   mute.gain.value=0;Object.assign(capture,{source,node,mute});
   node.port.onmessage=e=>{
    if(epoch!==captureID)return;
    if(e.data?.started&&(recState==='counting'||one&&recState==='pending')){
     recState='recording';render();say(one?'Recording now. Make one short sound.':'Recording now… one bar.');
    }
    if(e.data?.pcm instanceof Float32Array)finish(e.data.pcm,epoch);
   };
   node.onprocessorerror=()=>{if(epoch===captureID){cancelMic();say('Recording stopped. Please try again.');}};
   capture.guard=setTimeout(()=>{if(epoch===captureID){cancelMic();say('Recording timed out. Please try again.');}},one?3600:6600);
   source.connect(node);node.connect(mute);mute.connect(ctx.destination);
   if(one){say('Mic ready in a moment…');return;}
   const beats=[...$.countin.children];beats.forEach(b=>b.classList.remove('lit'));
   capture.clicks=[];capture.countTimers=[];
   for(let j=0;j<4;j++){
    const at=firstClick+j*BEAT;capture.clicks.push(cue(at,j===0));
    capture.countTimers.push(setTimeout(()=>{if(epoch===captureID&&recState==='counting')beats.forEach((b,k)=>b.classList.toggle('lit',k===j));},Math.max(0,(at-ctx.currentTime)*1000)));
   }
   recState='counting';render();say('Get ready… recording starts after four clicks.');
  }catch(e){stopTracks(stream);if(epoch!==captureID)return;dispose(capture);capture=null;recState='idle';render();say(e.name==='NotAllowedError'?'Microphone access was not allowed. You can still use the built-in sounds.':e.name==='NotFoundError'?'No microphone found. You can still use the built-in sounds.':'Could not start recording on this device.');}
 }
 $.simpleRec.addEventListener('click',()=>{
  const lane=capture?.simple?capture.lane:nextLane();
  if(Number.isInteger(lane))record(lane,true);
 });
 $.example.addEventListener('click',()=>{
  const lane=nextLane();
  if(lane===undefined||view()||recState!=='idle')return;
  (mode==='reply'?p2:p1)[lane]=[1,2,7][exampleN++%3];groove(lane);
  hideShare();render();plainMsg('Ready. Press Listen to hear it.');
 });
 feels.forEach((button,i)=>button.addEventListener('click',()=>{
  if(view()||recState!=='idle')return;
  feel=i;layers().forEach(groove);hideShare();render();plainMsg('');
 }));
 $.play.addEventListener('click',play);
 $.loop.addEventListener('click',()=>{loop=!loop;if(timer!==null)stop();refreshTransport();if(loop&&recState==='idle')play();});
 $.clear.addEventListener('click',()=>{if(mode==='new')first=[0,0];else answer=[0,0];voice=[0,0];if(!view())own().fill(null);feel=0;exampleN=0;stop();hideShare();plainMsg('');render();});
 $.record.addEventListener('click',()=>record());
 $.nudge.addEventListener('input',()=>applyNudge(Number($.nudge.value)));
 $.earlier.addEventListener('click',()=>applyNudge(timingOffset-10));
 $.later.addEventListener('click',()=>applyNudge(timingOffset+10));
 $.resetTiming.addEventListener('click',()=>applyNudge(0));
 $.audition.addEventListener('click',()=>sound().then(()=>voiceNote(ctx.currentTime)).catch(()=>micMsg('Could not play audio on this device.')));
 $.remove.addEventListener('click',()=>{stop();sample=null;storedVoice=null;voice=[0,0];hideShare();render();micMsg('Voice sample removed.');});
 $.demo.addEventListener('click',()=>{if(!isSound(first))first=[SEED,0x020110];stop();hideShare();plainMsg('');answer=first.map(autoBar);p2=[3,4,7];mode='demo';render();play();});
 $.includeHits.addEventListener('change',hideShare);
 $.shareNote.addEventListener('input',()=>{hideShare();persist();});
 $.openFile.addEventListener('click',()=>$.cardFile.click());
 $.cardFile.addEventListener('change',async ()=>{
  const file=$.cardFile.files[0];$.cardFile.value='';if(!file)return;
  try{
   if(file.size>15000)throw Error('Invalid postcard');
   const raw=await file.text();parsePostcard(raw);
   const id=crypto.randomUUID();sessionStorage.setItem('kaiku-local-card:'+id,raw);
   location.hash='open='+id;
  }catch{announce('Could not open that postcard. Choose a .kaiku file from the demo.');}
 });
 $.mainaction.addEventListener('click',()=>{
  if((mode==='new'&&!isSound(first))||(mode==='reply'&&!isSound(answer)))return;
  const mine=$.includeHits.checked&&hasOwnHits(), note=$.shareNote.value.trim();
  const pattern=makeHash(first,p1,s1,mode==='reply'?answer:null,p2,s2,mine);
  const blob=new Blob([JSON.stringify({kind:'kaiku-postcard',version:1,pattern,note})],{type:'application/json'});
  const objectURL=URL.createObjectURL(blob), a=document.createElement('a');
  a.href=objectURL;a.download=mode==='reply'?'kaiku-reply.kaiku':'kaiku-postcard.kaiku';document.body.append(a);a.click();a.remove();
  setTimeout(()=>URL.revokeObjectURL(objectURL),45000);
  const demo=new URL('./',location.href).href;
  const intro=note||(mode==='reply'?'I added a little sound to yours. Here’s what came back:':'I made you a little sound postcard. What would you add?');
  shareData={url:demo,text:intro+'\n\n'+demo+'\n\nUse “Open a postcard” to open the attached .kaiku file.'};
  $.shareurl.value=demo;$.messageText.value=shareData.text;$.sharebox.hidden=false;
  announce('Postcard downloaded. Attach the .kaiku file when sending the demo link.'+(mine?' Your recorded hits are included.':''));
 });
 $.copyMessage.addEventListener('click',async ()=>{
  if(!shareData)return;
  try{await navigator.clipboard.writeText(shareData.text);announce('Message and demo link copied. Remember to attach the downloaded postcard.');}
  catch{$.messageText.hidden=false;$.messageText.focus();$.messageText.select();announce('Copy the message and link from the text box.');}
 });
 $.shareurl.addEventListener('click',()=>$.shareurl.select());
 document.addEventListener('visibilitychange',()=>{if(document.hidden){stop();cancelMic();}});
 window.addEventListener('pagehide',()=>{stop();cancelMic();});
 window.addEventListener('hashchange',()=>location.reload());
 applyNudge(timingOffset);render();if(invalid)announce('This sound link is incomplete. You can start a new one.');
}
