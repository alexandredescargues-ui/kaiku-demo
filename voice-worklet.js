/* Capture local PCM starting at the same audio-clock boundary as the count-in. */
class KaikuCapture extends AudioWorkletProcessor {
 constructor(options){
  super();const o=options.processorOptions??{};
  this.startFrame=o.startFrame??currentFrame;this.beatFrame=o.beatFrame??this.startFrame;this.buf=new Float32Array(o.maxFrames??Math.ceil(sampleRate*2.5));
  this.pos=0;this.done=false;this.started=false;
  this.port.onmessage=e=>{if(e.data==='stop')this.finish();};
 }
 finish(){
  if(this.done)return;this.done=true;const pcm=this.buf.slice(0,this.pos);
  this.port.postMessage({pcm},[pcm.buffer]);
 }
 process(inputs,outputs){
  if(this.done)return false;
  const input=inputs[0]?.[0], frames=input?.length??outputs[0]?.[0]?.length??128;
  const skip=Math.min(frames,Math.max(0,this.startFrame-currentFrame));
  if(skip===frames)return true;
  if(!this.started&&currentFrame+frames>this.beatFrame){this.started=true;this.port.postMessage({started:true});}
  const take=Math.min(frames-skip,this.buf.length-this.pos);
  if(input)this.buf.set(input.subarray(skip,skip+take),this.pos);
  this.pos+=take;
  if(this.pos>=this.buf.length)this.finish();
  return !this.done;
 }
}
registerProcessor('kaiku-capture',KaikuCapture);
