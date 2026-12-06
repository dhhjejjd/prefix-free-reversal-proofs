"use strict";
function check(ell,d,m,a,pi) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const q=gcd(ell,d), g=gcd(ell,a), k=ell+d+m;
 const D=d/q, s=d===3?0:1, w=q===1?2:1;
 const mod=(x,n)=>((x%n)+n)%n;
 if(k>23 || ell<3*q || D<4 || D%2!==0 || (q>1 && m>0) || a<=0 || a>=ell ||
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
 const shorts=new Uint8Array(1<<d);
 for(let m=0;m<shorts.length;m++){
   let valid=true;
   for(let r=0;r<q;r++){
     let equal=false;
     for(let j=0;j<D;j++)if(((m>>(r+q*j))&1)===((m>>(r+q*((j+1)%D)))&1))equal=true;
     if(!equal){valid=false;break;}
   }
   shorts[m]=Number(valid);
 }
 if(queue.length!==num*2**m*(2**D-2)**q)throw Error("bad count "+[ell,d,m,a,pi,queue.length]);
 for(let x=0;x<seen.length;x++){
   const want=good[x&lm]&shorts[(x>>ell)&((1<<d)-1)];
   if(seen[x]!==want)throw Error("bad individual subset "+x);
 }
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


function* perm(a) {
 if(!a.length)yield [];
 for(let i=0;i<a.length;i++)for(const t of perm(a.slice(0,i).concat(a.slice(i+1))))yield [a[i],...t];
}
let ns=0, masksChecked=0;
for(const [l,d,m] of [[3,4,0],[3,4,1],[3,4,2],[3,4,3],[5,4,0],[5,4,1],[5,4,2],[5,4,3],[5,6,2],[6,8,0]]){
 let n=0, z=0, lo=Infinity, hi=0;
 for(const p of perm(id(l).slice(1)))for(let a=1;a<l;a++){
   const r=check(l,d,m,a,[0,...p]);n++;z+=r.checked;lo=Math.min(lo,r.count);hi=Math.max(hi,r.count);
 }
 console.log(JSON.stringify({l,d,m,n,all_pi_and_a:true,core_masks_checked:z,lo,hi}));
 ns+=n;masksChecked+=z;
}
for(const [l,d,m,a,p] of [[6,8,0,3,[0,2,1,3,5,4]],[9,12,0,2,[0,2,1,4,5,3,7,8,6]],[7,8,3,3,[0,2,3,4,5,6,1]]]){
 const r=check(l,d,m,a,p);ns++;masksChecked+=r.checked;console.log(JSON.stringify(r));
}
console.log(JSON.stringify({configurations:ns,core_masks_checked:masksChecked}));
