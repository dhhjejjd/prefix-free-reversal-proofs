console.log((function audit(){
function witnesses(n,s,t,need){
 const found=new Set(["0".repeat(n)]);
 let seed=1;
 function random(m){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%m}
 function add(bits){for(let j=0;j<n;j++){let key=bits.slice(j)+bits.slice(0,j);found.add(key);if(found.size>=need)return}}
 for(let trial=0;trial<80&&found.size<need;trial++){
 let v=random(n),path=[];
 while(!path.includes(v)){path.push(v);v=(v+(random(2)?s:t))%n}
 path=path.slice(path.indexOf(v));
 for(let i=0;i<path.length;i++){let a=path[i],succ=path[(i+1)%path.length],alt=(a+s)%n===succ?(a+t)%n:(a+s)%n;let j=path.indexOf(alt);if(j>=0){path=j<=i?path.slice(j,i+1):path.slice(j).concat(path.slice(0,i+1));i=-1}}
 add(Array.from({length:n},(_,i)=>+path.includes(i)).join(""));
 }
 if(found.size<need){
 function dfs(bits){if(found.size>=need)return;
 let changed=true;while(changed){changed=false;for(let i=0;i<n;i++){let j=(i+s)%n,k=(i+t)%n;
 if(bits[j]>=0&&bits[j]===bits[k]){if(bits[i]===1)return;if(bits[i]<0){bits[i]=0;changed=true}}
 if(bits[i]===1&&((bits[j]<0)!==(bits[k]<0))){if(bits[j]<0)bits[j]=1-bits[k];else bits[k]=1-bits[j];changed=true}
 }}
 let i=bits.indexOf(-1);if(i<0){add(bits.join(""));return}
 for(let b of [1,0]){let c=bits.slice();c[i]=b;dfs(c)}}
 dfs(Array(n).fill(-1))}
 if(found.size<need)throw Error([n,s,t]);return [...found].slice(0,need)
}
function gcd(a,b){return b?gcd(b,a%b):a}
let reps=0,pairs=0,checks=0;
for(let n=7;n<90;n++){let seen=new Set;
for(let s=1;s<n;s++)for(let t=s+1;t<n;t++){if(seen.has(s*n+t))continue;reps++;
let w=witnesses(n,s,t,n<10?8:17);
for(let u=1;u<n;u++){if(gcd(u,n)>1)continue;let a=u*s%n,b=u*t%n,idx=Math.min(a,b)*n+Math.max(a,b);if(seen.has(idx))continue;seen.add(idx);pairs++;
let distinct=new Set;for(let bits of w){let z=Array(n);for(let x=0;x<n;x++)z[x*u%n]=+bits[x];for(let x=0;x<n;x++)if(z[x]&&z[(x+a)%n]+z[(x+b)%n]!==1)throw Error("invalid witness");distinct.add(z.join(""));checks++}if(distinct.size!==w.length)throw Error("duplicate")}
}if(seen.size!==(n-1)*(n-2)/2)throw Error("coverage")}
return {reps,pairs,checks}
})());
