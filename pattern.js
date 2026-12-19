(()=>{
'use strict';
const MASK=0xffffff, SEED=0x110115, DEFAULT=[0,1,2], RATE=8000, MAX=2880;
const token=n=>n.toString(16).padStart(6,'0');
const STEPS=[7,8,9,10,11,12,13,14,16,17,19,21,23,25,28,31,34,37,41,45,50,55,60,66,73,80,88,97,107,118,130,143,157,173,190,209,230,253,279,307,337,371,408,449,494,544,598,658,724,796,876,963,1060,1166,1282,1411,1552,1707,1878,2066,2272,2499,2749,3024,3327,3660,4026,4428,4871,5358,5894,6484,7132,7845,8630,9493,10442,11487,12635,13899,15289,16818,18500,20350,22385,24623,27086,29794,32767];
const IDX=[-1,-1,-1,-1,2,4,6,8];
const clamp=(x,min,max)=>Math.min(max,Math.max(min,x));
const byte64=bytes=>btoa(String.fromCharCode(...bytes)).replace(/\+/g,'-').replace(/\//g,'_').replace(/=+$/,'');
const from64=value=>Uint8Array.from(atob(value.replace(/-/g,'+').replace(/_/g,'/')),c=>c.charCodeAt(0));
function decodeClip(encoded){
 const bytes=from64(encoded);
 if(bytes.length<5||bytes.length>2+Math.ceil(MAX/2))throw Error('Invalid sample');
 const total=(bytes[0]<<8)|bytes[1];
 if(total<128||total>MAX||bytes.length!==2+Math.ceil(total/2))throw Error('Invalid sample length');
 const out=new Float32Array(total);let val=0,ix=0;
 for(let i=0;i<total;i++){
  const n=(bytes[2+(i>>1)]>>(i%2*4))&15,s=STEPS[ix];
  const d=(s>>3)+(n&4?s:0)+(n&2?s>>1:0)+(n&1?s>>2:0);
  val=clamp(val+(n&8?-d:d),-32768,32767);ix=clamp(ix+IDX[n&7],0,88);out[i]=val/32768;
 }
 return out;
}
function encodeClip(samples,rate){
 const total=Math.min(MAX,Math.max(128,Math.ceil(samples.length*RATE/rate)));
 const out=new Uint8Array(2+Math.ceil(total/2));out[0]=total>>8;out[1]=total&255;
 let val=0,ix=0;
 for(let i=0;i<total;i++){
  const from=Math.floor(i*rate/RATE),to=Math.max(from+1,Math.floor((i+1)*rate/RATE));
  let sum=0;for(let j=from;j<to;j++)sum+=samples[j]||0;
  let dif=clamp(Math.round(sum/(to-from)*32767),-32768,32767)-val;
  const s=STEPS[ix];let n=dif<0?8:0,d=s>>3;dif=Math.abs(dif);
  for(const [bit,part] of [[4,s],[2,s>>1],[1,s>>2]])if(dif>=part){n|=bit;d+=part;dif-=part;}
  val=clamp(val+(n&8?-d:d),-32768,32767);ix=clamp(ix+IDX[n&7],0,88);out[2+(i>>1)]|=n<<(4*(i%2));
 }
 return byte64(out);
}
function trimHit(pcm,rate){
 const width=Math.max(1,Math.round(rate*.003)), rms=[];
 for(let i=0;i+width<=pcm.length;i+=width){let sq=0;for(let j=i;j<i+width;j++)sq+=pcm[j]*pcm[j];rms.push(Math.sqrt(sq/width));}
 if(!rms.length)return null;
 const strongest=Math.max(...rms), sorted=[...rms].sort((a,b)=>a-b);
 const threshold=Math.max(.006,sorted[Math.floor(sorted.length*.34)]*3.1,strongest*.11);
 const hit=rms.findIndex((v,i)=>v>=threshold&&(v>=threshold*1.6||rms[i+1]>=threshold*.65));
 if(hit<0)return null;
 const start=Math.max(0,hit*width-Math.round(rate*.005));
 let stop=pcm.length;
 // Keep the first strike; a short release after it prevents a cut mid-wave.
 let quiet=0;for(let i=hit+1;i<rms.length;i++){
  quiet=rms[i]<threshold*.5?quiet+1:0;
  if(quiet>=8&&i-hit>=16){stop=i*width;break;}
 }
 const cropped=pcm.slice(start,Math.min(stop,start+Math.floor(rate*.36)));let peak=0;
 for(const v of cropped)peak=Math.max(peak,Math.abs(v));
 if(peak<.01||cropped.length<rate*.017)return null;
 const gain=Math.min(8,.85/peak);
 for(let i=0;i<cropped.length;i++)cropped[i]*=gain*Math.min(1,i/(rate*.002),(cropped.length-1-i)/(rate*.012));
 return cropped;
}
const isSound=bars=>bars.some(Boolean);
const emptyClips=()=>[null,null,null];
function readHash(h){
 const fallback={mode:'new',first:[SEED,0],answer:[0,0],p1:[...DEFAULT],p2:[...DEFAULT],s1:emptyClips(),s2:emptyClips(),invalid:Boolean(h)};
 if(h.length>12500)return fallback;
 const legacy=/^#(r|a)=([\da-f]{6})(?:-([0-8]{3}))?(?:\.([\da-f]{6})(?:-([0-8]{3}))?)?$/i.exec(h);
 if(legacy){
  const [,kind,a,p1,b,p2]=legacy,first=[parseInt(a,16),0],answer=[parseInt(b||'0',16),0];
  if(!isSound(first)||(kind==='r'&&b)||(kind==='a'&&!isSound(answer)))return fallback;
  return {...fallback,mode:kind==='r'?'reply':'return',first,answer,p1:p1?[...p1].map(Number):[...DEFAULT],p2:p2?[...p2].map(Number):[...DEFAULT],invalid:false};
 }
 if(!h.startsWith('#k='))return fallback;
 const layers=h.slice(3).split('.');
 function parse(layer){
  const [base,...clips]=layer.split('~');
  if(!/^[a-f0-9]{12}-[0-8]{3}$/.test(base)||(clips.length!==0&&clips.length!==3))throw Error('Invalid pattern');
  const bars=[parseInt(base.slice(0,6),16),parseInt(base.slice(6,12),16)];
  if(!isSound(bars))throw Error('Empty pattern');
  return {bars,p:[...base.slice(13)].map(Number),clips:clips.length?clips.map(c=>{if(!c)return null;if(!/^[\w-]{6,1924}$/.test(c))throw Error('Invalid clip');decodeClip(c);return c;}):emptyClips()};
 }
 try{
  if(layers.length>2)return fallback;
  const a=parse(layers[0]),b=layers.length===2?parse(layers[1]):null;
  return {...fallback,mode:b?'return':'reply',first:a.bars,answer:b?.bars||[0,0],p1:a.p,p2:b?.p||[...DEFAULT],s1:a.clips,s2:b?.clips||emptyClips(),invalid:false};
 }catch{return fallback;}
}
function makeHash(first,p1,s1,answer,p2,s2,includeMine){
 const pack=(bars,kit,clips)=>{
  const keep=clips.map((c,row)=>bars.some(b=>b&(255<<(8*row)))?c:null);
  return bars.map(token).join('')+'-'+kit.join('')+(keep.some(Boolean)?'~'+keep.map(c=>c||'').join('~'):'');
 };
 return '#k='+pack(first,p1,!answer&&!includeMine?emptyClips():s1)+(answer?'.'+pack(answer,p2,includeMine?s2:emptyClips()):'');
}
function autoBar(first){
 let answer=0;
 for(let col=0;col<8;col++)if(first&(1<<col))answer|=1<<(16+(col+1)%8);
 for(let col=0;col<8;col++)if(first&(1<<(8+col)))answer|=1<<(8+(col+2)%8);
 return (answer||(first?0x420000:0))&MASK;
}
const P={SEED,DEFAULT,RATE,encodeClip,decodeClip,trimHit,readHash,makeHash,isSound,autoBar};
if(typeof module!=='undefined')module.exports=P;
else window.KaikuPattern=P;

})();
