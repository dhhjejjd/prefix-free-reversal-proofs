import FiniteMaximum
namespace LongCycles
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum AnalyticUpper
attribute [local instance] Classical.propDecidable
def num (n : Nat) (pos : 0<n) (x : Nat) : Fin n := ⟨x%n,Nat.mod_lt _ pos⟩
theorem num_add (n pos x y) : num n pos (x+y)=num n pos x+num n pos y := by
  apply Fin.ext; simp [num,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]
theorem num_self (n pos) (x : Fin n) : num n pos x.val=x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
theorem add_swap (i s t : Fin n) : (i+s)+t=(i+t)+s := by
  apply Fin.ext; simp only [Fin.val_add,Nat.mod_add_mod]; rw [Nat.add_assoc,Nat.add_comm s.val t.val,←Nat.add_assoc]
theorem add_comm (x y : Fin n) : x+y=y+x := by apply Fin.ext; simp [Fin.val_add,Nat.add_comm]
theorem diff_mod {n u v : Nat} (a : u<2*n) (b : v<n) (e : u%n=v) : u=v ∨ u=v+n := by
  by_cases lt : u<n
  · exact Or.inl ((Nat.mod_eq_of_lt lt).symm.trans e)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
    right; omega
theorem periodic_mod (F : Nat → Prop) (d) (per : ∀ x,F (x+d) ↔ F x) (t) :
    F t ↔ F (t%d) := by
  have times (j x) : F (x+d*j) ↔ F x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,per,ih]
  have h := times (t/d) (t%d)
  rwa [Nat.mod_add_div] at h

-- A finite list H certifies an unbounded statement about translations.
-- Every successor pair must meet its complement. Its points must cover
-- all residues of every candidate short period (possibly after adding n).
theorem translations (n : Nat) (wide : 16≤n) (s t : Fin n) (ns : 0<s.val) (nt : 0<t.val) (st : s≠t)
    (H : List (Fin n)) (short : H.length<n)
    (avoid : ∀ i,i+s∈H → i+t∉H)
    (cover : ∀ d,0<d → d≤15 → ∀ x : Fin d,∃ h∈H, ∃ j : Nat,(h.val+j*n)%d=x.val) :
    ∃ f : Fin 17 → {P // Good s t P},Function.Injective f := by
  classical
  let pos : 0<n := by omega
  let F : Bijection (Fin n) (Fin n) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  let C := ofFin F
  let region := C.items.filter (fun i => decide (i∉H))
  have live : region≠[] := by
    obtain ⟨x,hx⟩ := IndependentHoles.pick C H (by rw [show C.size=n from fin_size F]; exact short)
    have m : x∈region := List.mem_filter.mpr ⟨C.covers _,decide_eq_true hx⟩
    intro e; rw [e] at m; contradiction
  have mx i (h : i∉H) : i∈region := List.mem_filter.mpr ⟨C.covers _,decide_eq_true h⟩
  have fixed (q i : Fin n) (nz : 0<q.val) : i+q≠i := by
    intro e
    have ee := congrArg Fin.val e
    change (i.val+q.val)%n=i.val at ee
    have := diff_mod (by have := i.isLt; have := q.isLt; omega) i.isLt ee
    have := q.isLt; omega
  have apart i : i+s≠i+t := by
    rw [add_comm i s,add_comm i t]; exact fun e => st (add_inj i e)
  obtain ⟨P,sub,yes,_,ok⟩ := InducedCycle.within C region (fun i => i+s) (fun i => i+t)
    (fun i => fixed _ _ ns) (fun i => fixed _ _ nt) apart ⟨live,fun i _ => by
      by_cases h : i+s∈H
      · exact Or.inr (mx _ (avoid i h))
      · exact Or.inl (mx _ h)⟩
  let R (i : Nat) : Fin n → Prop := fun x => P (x+num n pos i)
  let seq (x : Nat) := P (num n pos x)
  have seqN x : seq (x+n) ↔ seq x := by simp [seq,num]
  have distinct (i j : Nat) (lt : i<j) (lj : j≤15) (eq : R i=R j) : False := by
    let d := j-i
    have dp : 0<d := by dsimp [d]; omega
    have ds : d≤15 := by dsimp [d]; omega
    have e (x : Nat) : seq (x+i) ↔ seq (x+j) := by
      have z := congrFun eq (num n pos x)
      simpa only [seq,R,num_add] using Iff.of_eq z
    have per (x) : seq (x+d) ↔ seq x := by
      have z := e (x+n-i)
      rw [show x+n-i+i=x+n by omega,show x+n-i+j=x+d+n by dsimp [d]; omega,seqN,seqN] at z
      exact z.symm
    obtain ⟨v,hv⟩ := yes
    have hit : seq v.val := by simpa only [seq,num_self] using hv
    obtain ⟨h,mem,b,q⟩ := cover d dp ds ⟨v.val%d,Nat.mod_lt _ dp⟩
    have got := (periodic_mod seq d per (h.val+b*n)).mpr (q.symm ▸ ((periodic_mod seq d per v.val).mp hit))
    have same : num n pos (h.val+b*n)=h := by
      apply Fin.ext; simp [num,Nat.mod_eq_of_lt h.isLt]
    change P (num n pos _) at got; rw [same] at got
    exact (of_decide_eq_true (List.mem_filter.mp (sub h got)).2 : h∉H) mem
  let target (i : Fin 17) : {P // Good s t P} :=
    if i.val=16 then ⟨fun _ => False,fun _ h => False.elim h⟩
    else ⟨R i.val,rotate_good s t _ P ok⟩
  have nonemptyR (i : Nat) : R i≠(fun _ => False) := by
    obtain ⟨v,hv⟩ := yes
    obtain ⟨k,e⟩ := onto_self C (fun x => x+num n pos i) (add_inj _) v
    have h : R i k := by change P (k+num n pos i); rw [←e] at hv; exact hv
    exact fun eq => Eq.mp (congrFun eq k) h
  refine ⟨target,?_⟩
  intro i j eq
  have e := congrArg Subtype.val eq; apply Fin.ext
  have ii := i.isLt; have jj := j.isLt
  by_cases di : i.val=16 <;> by_cases dj : j.val=16
  · omega
  · simp only [target,if_pos di,if_neg dj] at e; exact False.elim (nonemptyR _ e.symm)
  · simp only [target,if_pos dj,if_neg di] at e; exact False.elim (nonemptyR _ e)
  · simp only [target,if_neg di,if_neg dj] at e
    by_cases lt : i.val<j.val
    · exact False.elim (distinct _ _ lt (by omega) e)
    · by_cases gt : j.val<i.val
      · exact False.elim (distinct _ _ gt (by omega) e.symm)
      · omega

theorem residue17 : ∀ d : Fin 16,∀ x : Fin d.val,∃ i : Fin d.val,(17*i.val)%d.val=x.val := by decide
theorem large (n : Nat) (wide : 253≤n) (s t : Fin n) (ns : 0<s.val) (lt : s.val<t.val) :
    ∃ f : Fin 17 → {P // Good s t P},Function.Injective f := by
  classical
  let d := t.val-s.val
  have dp : 0<d := by dsimp [d]; omega
  have db : d<n := by have := t.isLt; dsimp [d]; omega
  let e := if d<15 ∨ n-d<15 then 17 else 1
  let H := (List.finRange 15).map (fun i => num n (by omega) (e*i.val))
  apply translations n (by omega) s t ns (by omega) (fun eq => by subst t; omega) H (by simp [H]; omega)
  · intro x first second
    obtain ⟨i,_,ax⟩ := List.mem_map.mp first
    obtain ⟨j,_,ay⟩ := List.mem_map.mp second
    have eq : (x+s)+num n (by omega) d=x+t := by
      apply Fin.ext
      simp only [Fin.val_add,num,Nat.mod_add_mod,Nat.add_mod_mod]
      rw [Nat.add_assoc,show s.val+d=t.val by dsimp [d]; omega]
    rw [← ax,← ay,←num_add] at eq
    have a := congrArg Fin.val eq
    change (e*i.val+d)%n=(e*j.val)%n at a
    have ii := i.isLt; have jj := j.isLt
    by_cases small : d<15 ∨ n-d<15
    · simp only [e,if_pos small] at a
      rw [Nat.mod_eq_of_lt (by omega : 17*j.val<n)] at a
      rcases diff_mod (by omega) (by omega) a with p|p <;> omega
    · simp only [e,if_neg small,Nat.one_mul] at a
      rw [Nat.mod_eq_of_lt (by omega : j.val<n)] at a
      rcases diff_mod (by omega) (by omega) a with p|p <;> omega
  · intro k pos bound x
    have get (i : Fin 15) : num n (by omega) (e*i.val)∈H := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    by_cases small : d<15 ∨ n-d<15
    · obtain ⟨i,eq⟩ := residue17 ⟨k,by omega⟩ x
      let j : Fin 15 := ⟨i.val,by have := i.isLt; omega⟩
      refine ⟨_,get j,0,?_⟩
      have il : i.val<k := i.isLt
      simp only [num,j,e,if_pos small,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt (by omega : 17*i.val<n)]
      exact eq
    · let j : Fin 15 := ⟨x.val,by have := x.isLt; omega⟩
      refine ⟨_,get j,0,?_⟩
      simp [num,j,e,small,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt (by have := x.isLt; omega : x.val<n)]
#print axioms translations
#print axioms large
end LongCycles
