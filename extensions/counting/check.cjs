'use strict';
const assert=(c,msg)=>{if(!c)throw Error(msg)};
const range=n=>Array.from({length:n},(_,i)=>i);
const mod=(v,g)=>((v%g)+g)%g;
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n};
const mkS=(g,steps)=>new Set(steps.flatMap(x=>[x,g-x]));
const universe=g=>(1<<g)-1;
function supportExperiment(g, S) {
 const O=range(g).filter(k=>k&&!S.has(k));
 const perm=range(g);O.forEach((x,i)=>perm[x]=O[(i+1)%O.length]);
 const rot=(x,a)=>((x<<a)|(x>>(g-a)))&universe(g);
 const pm=x=>range(g).reduce((z,i)=>z|((x>>i&1)<<perm[i]),0);
 const obstacles=[];
 for(let mask=0;mask<universe(g);mask++){
   if(range(g).every(a=>!(mask>>a&1)||pm(rot(mask,g-a))===rot(mask,g-a)))obstacles.push(mask);
 }
 const covered=x=>obstacles.some(b=>(b&x)===x);
 const comp=[];
 const seen=new Set();
 for(let i=0;i<g;i++)if(!seen.has(i)){
   const cc=[i];seen.add(i);
   for(let j=0;j<cc.length;j++)for(const z of O){const y=(cc[j]+z)%g;if(!seen.has(y)){seen.add(y);cc.push(y);}}
   comp.push(cc);
 }
 const inside=(x,cc)=>cc.some(u=>(x>>u&1)&&cc.some(v=>(x>>v&1)&&O.includes(mod(u-v,g))));
 let loss=0;
 for(let x=0;x<=universe(g);x++){
   const expected=O.length?comp.some(cc=>!inside(x,cc)):x!==universe(g);
   assert(covered(x)===expected,'component formula');
   if(expected)loss+=3**pop(x);
 }
 return {loss,comp:comp.map(x=>x.length)};
}
let num=0;
for(let g=3;g<=9;g++)for(let x=0;x<(1<<Math.floor(g/2));x++){
 const S=mkS(g,range(Math.floor(g/2)).filter(j=>x>>j&1).map(j=>j+1));
 supportExperiment(g,S);num++;
}
console.log(JSON.stringify({small_exact_supports:num}));
function bfsVariant(g,h,S) {
 const ell=g*h,k=ell+3, f=k,z=k+1,a=g;
 assert(ell%3!==0&&k<27,'test limitations');
 const O=range(g).filter(x=>x&&!S.has(x));
 const pi=range(ell);O.forEach((x,i)=>pi[x]=O[(i+1)%O.length]);
 const p=range(k+2).map(x=>x<ell?(x+1)%ell:x<k?ell+(x+1-ell)%3:z);
 const b=range(k+2).map(x=>x===0?f:x===a?ell:x<ell?pi[x]:x<ell+2?pi[a]:x<k?x:z);
 const seen=new Uint8Array(1<<k);const queue=[0,1];seen[0]=seen[1]=1;
 for(let j=0;j<queue.length;j++)for(const t of [p,b]){
   const q=queue[j];let w=0;for(let i=0;i<k;i++)if(q>>t[i]&1)w|=1<<i;
   if(!seen[w]){seen[w]=1;queue.push(w);}
 }
 const s=2**h-1;
 const good=supportExperiment(g,S);
 assert(h===2,'loss test currently base3');
 const guess=1+8*((1+s)**g-good.loss);
 assert(queue.length+1===guess,'literal DFA reversed via BFS');
 return {g,h,component_sizes:good.comp,state_count:guess};
}
for(const [g,S] of [[5,mkS(5,[1])],[8,mkS(8,[1,3,4])],[7,mkS(7,[1])],[8,mkS(8,[1,4])]])
 console.log(JSON.stringify(bfsVariant(g,2,S)));

function allCliques(verts, adj) {
 const result=[];
 const walk=(remaining,n)=>{
  result[n]=(result[n]||0)+1;
  for(let i=0;i<remaining.length;i++){
    const v=remaining[i];
    walk(remaining.slice(i+1).filter(w=>adj(v,w)),n+1);
  }
 };
 walk(verts,0);
 return result;
}
let count=0, seed=0x12345678;
const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
for(let n=3;n<=6;n++)for(let trial=0;trial<13;trial++){
 const original=range(n).map(()=>new Set());
 let edges=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(trial===0||(trial!==1&&random()%2)){
  original[i].add(j);original[j].add(i);edges++;
 }
 const labels=range(n).map(i=>4**i);
 let g=6*labels.at(-1)+1;while(g%3===0)g++;
 const S=new Set();
 for(let i=0;i<n;i++)for(const j of original[i])S.add(mod(labels[i]-labels[j],g));
 const root=allCliques([...S],(u,v)=>S.has(mod(u-v,g)));
 const counts=allCliques(range(n),(u,v)=>original[u].has(v));
 const target=[1,g,g*edges];
 for(let k=3;k<=n+2;k++){
  const actual=g*(root[k-1]||0)/k;
  const expected=2*g*(counts[k]||0);
  assert(actual===expected,'translated clique multiplicity');
  target[k]=actual;
 }
 const s=(1n<<BigInt(n+2))-1n;
 const payload=target.reduce((z,c,i)=>z+BigInt(c)*s**BigInt(i),0n);
 const extracted=(payload-1n-BigInt(g)*s-BigInt(g*edges)*s*s)/BigInt(2*g);
 for(let k=3;k<=n;k++)assert(extracted/s**BigInt(k)%s===BigInt(counts[k]||0),'digit extraction');
 count++;
}
console.log(JSON.stringify({independent_Cayley_and_radix_controls:count}));
