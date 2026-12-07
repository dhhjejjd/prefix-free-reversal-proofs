from optimal_rank_witness import rank_witness,least_rank
def states(seed,letters,rev):
 seen={seed}; stack=[seed]
 while stack:
  x=stack.pop()
  for a in letters:
   y=sum(1<<i for i,j in enumerate(a) if x>>j&1) if rev else a[x]
   if y not in seen:seen.add(y);stack.append(y)
 return seen
k=0
for n in range(2,9):
 for r in range(2,9):
  if n>2**r or r>2**n:continue
  d=rank_witness(n,r);a=d["letters"];start=d["start"]; masks=states(sum(1<<i for i in d["final"]),a,True); q=states(start,a,False)
  assert len(masks)==r and len({tuple(m>>i&1 for m in masks) for i in q})==n and max(len(set(t)) for t in a)==least_rank(n,r),(n,r)
  k+=1
print(k,"two-sided state counts and attained ranks verified")
