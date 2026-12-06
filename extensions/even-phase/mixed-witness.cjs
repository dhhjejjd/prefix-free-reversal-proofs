'use strict';
// Two proofs with explicit transitions, not a search.
const ell=6,d=8,m=1,q=2;
const p=[1,2,3,4,5,0,7,8,9,10,11,12,13,6,14,16,16];
const b=[15,7,2,3,4,5,1,14,1,10,11,12,13,6,8,16,16];
const check=(truth,msg)=>{if(!truth)throw Error(msg);};
function pre(mask,t) {let out=0;for(let i=0;i<t.length;i++)if((mask>>t[i])&1)out|=1<<i;return out;}
function fromIndices(xs){return xs.reduce((v,i)=>v|(1<<i),0);}
const states=x=>p.map((_,i)=>i).filter(i=>x>>i&1).map(i=>i<6?'L'+i:i<14?'S'+(i-6):i===14?'F1':i===15?'f':'z');
const same=(arr,set)=>arr.length===set.length&&arr.every(v=>set.includes(v));
const expected=[['L0'],['L1'],['S0','S2'],['F1','S7'],['F1','S6'],['S1','S5']];
let v=1<<15;
const shortTrace=[];
for(const [i,word] of ['b','ppppp','b','b','p','b'].entries()){
 for(const x of word)v=pre(v,x==='p'?p:b);
 const labels=states(v);
 check(same(labels,expected[i]),"explicit alternating witness");
 shortTrace.push([word,labels]);
}
console.log(JSON.stringify({alternating_witness:shortTrace}));
// The allowed final gate for the second witness must have h=5 and j=1 or 5.
// Reconstruct all unconstrained bits of those two inverse gates directly.
const pi=[0,2,3,5,4,1], h=5, y=0;
const targetL=new Set([1,2,3,4]), targetS=new Set([0,1,3,4]);
const ph=x=>(h+pi[(x-h+ell)%ell])%ell;
const normL=x=>(x+ell-1)%ell;
const necessary=(L,S)=>{
  const evenEq=[0,2,4,6].some(j=>S.has(j)===S.has((j+2)%d));
  const oddEq=[1,3,5,7].some(j=>S.has(j)===S.has((j+2)%d));
  return [0,1,2,3,4,5].some(i=>!L.has(i)&&(i%2?oddEq:evenEq));
};
check(necessary(targetL,targetS),'target should have the weaker necessary condition');
const pred=[];
for(const j of [1,5])for(const freeL of [0,1])for(const freeS of [0,1]){
 const L=new Set([...targetL].map(x=>normL(ph(x))));
 if(targetS.has(j))L.add(normL(ph(y)));
 if(freeL)L.add(normL(h));
 const S=new Set(targetS);
 S.delete(j);S.delete(j+q);S.delete(j+1);
 if(freeS)S.add(j+q);
 check(!necessary(L,S),'every literal inverse violates the necessary condition');
 pred.push({j,freeL,freeS,L:[...L].sort(),S:[...S].sort()});
}
console.log(JSON.stringify({weaker_condition_is_insufficient:pred}));
