"""Generate positive certificates for the bounded cyclic-group lemmas."""
from pathlib import Path
import math
import random
import sys

def witnesses(n, s, t):
    rng = random.Random(n*100000+s*256+t)
    masks = {0}
    full = (1 << n) - 1
    def add(bits):
        mask = sum(1 << i for i in bits)
        for _ in range(n):
            masks.add(mask)
            mask = ((mask << 1) & full) | (mask >> (n-1))
    for _ in range(1000):
        x = rng.randrange(n)
        order = []
        while x not in order:
            order.append(x)
            x = (x+rng.choice((s,t))) % n
        order = order[order.index(x):]
        while True:
            for i,x in enumerate(order):
                nxt = order[(i+1) % len(order)]
                other = (x+t)%n if (x+s)%n==nxt else (x+s)%n
                if other in order:
                    j = order.index(other)
                    order = order[j:i+1] if j<=i else order[j:]+order[:i+1]
                    break
            else:
                break
        add(order)
        if len(masks)>=17:
            break
    if len(masks)<17:
        def search(bits):
            if len(masks)>=17:
                return
            while True:
                changed = False
                for i in range(n):
                    u,v=(i+s)%n,(i+t)%n
                    if bits[u]>=0 and bits[u]==bits[v]:
                        if bits[i]==1:
                            return
                        if bits[i]<0:
                            bits[i]=0
                            changed=True
                    if bits[i]==1 and ((bits[u]<0)!=(bits[v]<0)):
                        if bits[u]<0:
                            bits[u]=1-bits[v]
                        else:
                            bits[v]=1-bits[u]
                        changed=True
                if not changed:
                    break
            if -1 not in bits:
                add(i for i in range(n) if bits[i])
                return
            i=bits.index(-1)
            for b in (1,0):
                v=bits.copy()
                v[i]=b
                search(v)
        search([-1]*n)
    result=sorted(masks)[:17]
    assert len(result)==17
    assert all(not (D>>i&1) or ((D>>((i+s)%n))^(D>>((i+t)%n)))&1
               for D in result for i in range(n))
    return result

def array(items):
    return "#["+",".join(items)+"]"

def level(n):
    units=[u for u in range(1,n) if math.gcd(n,u)==1]
    bases={}
    rows=["default"]
    for d in range(1,n):
        u=next((u for u in units if 15<=u*d%n<=n-15),None)
        if u is not None:
            rows.append(f"⟨{u},{pow(u,-1,n)},#[]⟩")
            continue
        refs=["default"]
        for s in range(1,n-d):
            t=s+d
            (p,q),c=min((tuple(sorted((s*c%n,t*c%n))),c) for c in units)
            if (p,q) not in bases:
                bases[p,q]=(len(bases),witnesses(n,p,q))
            refs.append(f"⟨{bases[p,q][0]},{c},{pow(c,-1,n)}⟩")
        rows.append("⟨0,0,"+array(refs)+"⟩")
    base=array(f"⟨{p},{q},{ms}⟩" for (p,q),(_,ms) in bases.items())
    data=f"private def book{n} : Book := ⟨{base},{array(rows)}⟩\n"
    proof=f"theorem level{n} : Enough {n} := checked_enough {n} (by decide) book{n} (by decide)\n"
    return data+proof,len(bases)

def main(out):
    modules=[]
    total=0
    for start in range(16,253,12):
        stop=min(252,start+11)
        name=f"CycleBook{start}"
        modules.append((name,start,stop))
        text="import CycleTransfer\nnamespace CycleBooks\nopen CycleTransfer ExactUpper\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        for n in range(start,stop+1):
            chunk,count=level(n)
            text+=chunk
            total+=count
        text+="end CycleBooks\n"
        (out/(name+".lean")).write_bytes(text.encode())
    text="".join("import "+name+"\n" for name,_,_ in modules)
    text+="namespace AllParameters\nopen ExactUpper CycleBooks\n"
    for _,start,stop in modules:
        text+=f"private theorem range{start} (n : Nat) (lo : {start}≤n) (hi : n≤{stop}) : Enough n := by\n"
        for n in range(start,stop+1):
            text+=f"  by_cases e : n={n}\n  · exact e.symm ▸ level{n}\n"
        text+="  omega\n"
    text+="theorem covered (n : Nat) (lo : 16≤n) (hi : n≤252) : Enough n := by\n"
    for _,start,stop in modules[:-1]:
        text+=f"  by_cases b{stop} : n≤{stop}\n  · exact range{start} n (by omega) b{stop}\n"
    text+=f"  exact range{modules[-1][1]} n (by omega) hi\n"
    text+="theorem exact (n : Nat) (lo : 12≤n) : Exact n := by\n  by_cases small : n≤17\n  · exact FiniteMaximum.exact_range n lo small\n  apply assemble n (by omega)\n  intro l _ _ low\n  by_cases hi : l≤252\n  · exact covered l low hi\n  · exact LongCycles.large l (by omega)\n#print axioms exact\nend AllParameters\n"
    (out/"AllParameters.lean").write_bytes(text.encode())
    print(f"{total} representative step pairs, {len(modules)} certificate modules")

if __name__=="__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)

