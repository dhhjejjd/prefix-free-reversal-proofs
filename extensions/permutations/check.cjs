"use strict";
function check(ell,d,m,a,pi) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const q=gcd(ell,d), g=gcd(ell,a), k=ell+d+m;
 const D=d/q, s=d===3?0:1, w=q===1?2:1;
 const mod=(x,n)=>((x%n)+n)%n;
 if(k>23 || ell<3*q || D<3 || D%2===0 || a<=0 || a>=ell ||
    pi.length!==ell || new Set(pi).size!==ell || pi[0]!==0 ||
    pi.some(x=>x<0||x>=ell)) throw Error("bad input");
 const f=k,z=k+1, lm=(1<<ell)-1;
 const p=Array.from({length:k+2},(_,i)=>i<ell?(i+1)%ell:
   i<ell+d?ell+(i-ell+1)%d:i>=f?z:i);
 const b=Array.from({length:k+2},(_,i)=>{
   if(i===0)return f;
   if(i===a)return ell+s;
   if(i<ell)return pi[i];
   if(i===ell || i===ell+q)return pi[a];
   if(i<ell+d)return m&&i===ell+w?ell+d:ell+(i-ell+s)%d;
   if(i>=f)return z;
   return i===k-1?ell+(w+s)%d:i+1;
 });
 const ori=new Set([0]), oq=[0];
 for(let i=0;i<oq.length;i++)for(const t of [p,b])if(!ori.has(t[oq[i]])){ori.add(t[oq[i]]);oq.push(t[oq[i]]);}
 const bp=(x,t)=>{
   let y=0;
   for(let i=0;i<k;i++)if(x&(1<<t[i]))y|=1<<i;
   return y;
 };
 const seen=new Uint8Array(1<<k), queue=[0,1];seen[0]=seen[1]=1;
 for(let i=0;i<queue.length;i++)for(const t of [p,b]){
   const y=bp(queue[i],t);
   if(!seen[y]){seen[y]=1;queue.push(y);}
 }
 if(ori.size!==k+2 || Array.from({length:k},(_,i)=>seen[1<<i]).includes(0))throw Error("not minimal");
 const tr=(x,h)=>((x<<h)|(x>>(ell-h)))&lm;
 const hinv=Array(ell);for(let i=0;i<ell;i++)hinv[pi[i]]=i;
 const pm=(x,h,t)=>{
   let y=0;for(let i=0;i<ell;i++)if(x>>i&1)y|=1<<mod(h+t[mod(i-h,ell)],ell);
   return y;
 };
 const fam=new Set();
 for(let u=0;u<(1<<g)-1;u++){
   let b=0;
   for(let i=0;i<ell;i++)if(u>>(i%g)&1)b|=1<<i;
   fam.add(b);
 }
 while(true){
   const del=[];
   for(const b of fam){
     let ok=fam.has(tr(b,1));
     for(let h=0;ok&&h<ell;h++)if(b>>h&1)ok=fam.has(pm(b,h,pi))&&fam.has(pm(b,h,hinv));
     if(!ok)del.push(b);
   }
   if(!del.length)break;
   for(const b of del)fam.delete(b);
 }
 const good=new Uint8Array(1<<ell);
 for(let cm=0;cm<=lm;cm++){
   const holes=lm^cm;
   good[cm]=Number(![...fam].some(b=>(holes&b)===holes));
 }
 const num=good.reduce((a,b)=>a+b,0);
 if(queue.length!==num*2**(d+m))throw Error("bad count");
 for(let x=0;x<seen.length;x++) if(seen[x]!==good[x&lm])throw Error("bad individual subset "+x);
 return {ell,d,m,a,q,g,count:queue.length+1,family:fam.size,checked:seen.length};
}
const id=n=>Array.from({length:n},(_,i)=>i);
function groupPi(ell,d,a,b) {
 const result=id(ell), g=(function gcd(a,b){return b?gcd(b,a%b):a})(ell,a);
 const q=(function gcd(a,b){return b?gcd(b,a%b):a})(ell,d);
 for(let t=0;t<b;t++) {
   let cycle;
   for(let phase=0;phase<q;phase++){
     const reps=[];
     for(let h=t;h<g;h+=b){
       const point=id(ell).find(x=>x>0&&x%g===h&&x%q===phase);
       if(point===undefined)break;
       reps.push(point);
     }
     if(reps.length===g/b){cycle=reps;break;}
   }
   if(!cycle)throw Error("no common phase");
   cycle.forEach((x,i)=>result[x]=cycle[(i+1)%cycle.length]);
 }
 return result;
}

const cases=[[8,6,0,4,2],[8,6,0,4,4],[8,6,1,4,2],[8,6,1,2,2],
 [6,5,2,3,1],[6,5,2,3,3],[8,3,3,4,2],[8,3,3,4,1],
 [12,9,0,6,3],[12,9,0,6,6]];
for(const [l,d,m,a,b] of cases){
 const r=check(l,d,m,a,groupPi(l,d,a,b));
 const expected=1+2**(d+m)*(2**(l/b)-1)**b;
 if(r.count!==expected)throw Error("wrong closed form");
 console.log(JSON.stringify({...r,b}));
}
// Additional non-constructed permutations, with a reproducible seed.
let rng=0x32fe8837;
const next=()=>{rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0;};
let tested=0,checked=0;
for(const [l,d,m,a,q] of [[6,3,2,2,3],[7,3,2,4,1],[8,6,1,4,2],
 [8,6,1,2,2],[9,6,0,3,3],[10,5,0,4,5],[7,5,2,2,1],[8,9,0,2,1]]){
 if(l<3*q || d/q<3)continue;
 for(let j=0;j<12;j++){
   const pi=id(l);
   for(let i=l-1;i>0;i--){
      const opt=id(i+1).filter(x=>x>0&&x%q===i%q);
      const k=opt[next()%opt.length];
      [pi[i],pi[k]]=[pi[k],pi[i]];
   }
   const r=check(l,d,m,a,pi);tested++;checked+=r.checked;
 }
}
console.log(JSON.stringify({random_permutations:tested,core_masks_checked:checked}));


const secondPi=[0,6,2,3,4,5,7,1];
const second=check(8,6,0,4,secondPi);
if(second.count!==15553)throw Error("unrestricted second witness");
const fullPi=[0,4,2,3,1,5,6,7];
const full=check(8,6,0,4,fullPi);
if(full.count!==16321)throw Error("unrestricted maximum witness");
console.log(JSON.stringify({second,full}));

// Exceptional drifts are now included, not rejected as underqualified.
function driftIndex(l,d,a,pi) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const q=gcd(l,d),tau=d===3?0:1;
 let e=q;
 for(let u=1;u<l;u++)if(u!==a)e=gcd(e,Math.abs(pi[u]-u-tau));
 return e;
}
for(const [l,d,m,a,pi,want,expected] of [
 [8,6,0,1,[0,1,3,2,5,4,7,6],2,16321],
 [8,6,2,1,[0,1,3,2,5,4,7,6],2,65281],
 [8,6,2,3,[0,2,1,3,5,4,7,6],2,65281],
 [12,9,0,2,[0,2,1,4,5,3,7,8,6,10,11,9],3,2096641],
 [12,9,1,2,[0,2,1,4,5,3,7,8,6,10,11,9],3,4193281],
 [12,9,2,2,[0,2,1,4,5,3,7,8,6,10,11,9],3,8386561]]) {
 const e=driftIndex(l,d,a,pi);
 if(e!==want)throw Error('wrong exceptional index');
 const r=check(l,d,m,a,pi);
 if(r.count!==expected)throw Error('wrong exceptional count: '+JSON.stringify([r,expected]));
 console.log(JSON.stringify({exceptional:true,e,...r}));
}
