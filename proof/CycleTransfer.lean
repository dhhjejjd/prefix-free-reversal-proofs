import ExactUpper
namespace CycleTransfer
open CanonicalReversal FiniteResidual BinaryReduction LongCycles AnalyticUpper InnerCollision ExactUpper
def mulMap (n : Nat) (pos : 0<n) (c : Nat) (x : Fin n) := num n pos (c*x.val)
theorem mul_add (n pos c) (x y : Fin n) :
    mulMap n pos c (x+y)=mulMap n pos c x+mulMap n pos c y := by
  apply Fin.ext
  simp only [mulMap,num,Fin.val_add,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_add]
theorem inv_mul (n pos c k) (unit : c*k%n=1) (x : Fin n) :
    mulMap n pos k (mulMap n pos c x)=x := by
  apply Fin.ext
  simp only [mulMap,num,Nat.mul_mod_mod,←Nat.mul_assoc]
  rw [Nat.mul_comm k c,←Nat.mod_mul_mod,unit,Nat.one_mul,Nat.mod_eq_of_lt x.isLt]
def EnoughAt (s t : Fin n) := ∃ f : Fin 17 → {P // Good s t P},Function.Injective f
theorem unscale (n pos c k) (unit : c*k%n=1) (s t : Fin n)
    (suff : EnoughAt (mulMap n pos c s) (mulMap n pos c t)) : EnoughAt s t := by
  obtain ⟨f,inj⟩ := suff
  let p i x := (f i).val (mulMap n pos c x)
  have ok i : Good s t (p i) := by
    intro x hx
    have h := (f i).property _ hx
    simpa only [p,mul_add] using h
  refine ⟨fun i => ⟨p i,ok i⟩,?_⟩
  intro i j eq; apply inj; apply Subtype.ext; funext x
  have e := congrFun (congrArg (fun z : {P // Good s t P} => z.val) eq) (mulMap n pos k x)
  change (f i).val (mulMap n pos c (mulMap n pos k x))=(f j).val _ at e
  have un : k*c%n=1 := by rw [Nat.mul_comm]; exact unit
  simpa only [inv_mul _ _ k c un] using e

theorem flip_steps (s t : Fin n) (suff : EnoughAt t s) : EnoughAt s t := by
  classical
  obtain ⟨f,inj⟩ := suff
  have ok i : Good s t (f i).val := by
    intro x hx; have h := (f i).property x hx
    by_cases a : (f i).val (x+s) <;> by_cases b : (f i).val (x+t) <;> simp_all
  exact ⟨fun i => ⟨(f i).val,ok i⟩,fun {_ _} e => inj (Subtype.ext (congrArg (fun z : {P // Good s t P} => z.val) e))⟩

theorem gap (n : Nat) (wide : 16≤n) (s t : Fin n) (ns : 0<s.val) (nt : 0<t.val) (st : s≠t)
    (d : Nat) (left : 15≤d) (right : d+15≤n) (diff : s+num n (by omega) d=t) : EnoughAt s t := by
  let pos : 0<n := by omega
  let H := (List.finRange 15).map (fun i => num n pos i.val)
  apply translations n wide s t ns nt st H (by simp [H]; omega)
  · intro x h1 h2
    obtain ⟨i,_,p⟩ := List.mem_map.mp h1; obtain ⟨j,_,q⟩ := List.mem_map.mp h2
    have eq : (x+s)+num n pos d=x+t := by
      rw [←diff]; apply Fin.ext; simp only [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
    rw [←p,←q,←num_add] at eq
    have z := congrArg Fin.val eq
    have ii := i.isLt; have jj := j.isLt
    change (i.val+d)%n=j.val%n at z
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z; omega
  · intro k hk bound x
    let i : Fin 15 := ⟨x.val,by have := x.isLt; omega⟩
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,0,by
      simp [num,i,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt (by have := x.isLt; omega : x.val<n)]⟩

theorem from_masks (s t : Fin n) (ds : List Nat) (nd : ds.Nodup) (len : 17≤ds.length)
    (all : ∀ d,d∈ds → CycleAudit.Good n s.val t.val d) : EnoughAt s t := by
  let code (i : Fin 17) := ds[i.val]'(by have := i.isLt; omega)
  let p i (x : Fin n) := (code i).testBit x.val=true
  have mem i : code i∈ds := List.getElem_mem _
  have good i : Good s t (p i) := by
    intro x hit
    have h := (all _ (mem i)).2 x hit
    change ((code i).testBit ((x.val+s.val)%n)=true ↔ ¬(code i).testBit ((x.val+t.val)%n)=true)
    cases a : (code i).testBit ((x.val+s.val)%n) <;> cases b : (code i).testBit ((x.val+t.val)%n) <;> simp_all
  refine ⟨fun i => ⟨p i,good i⟩,?_⟩
  intro i j eq
  have same : code i=code j := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases h : b<n
    · have e := congrFun (congrArg (fun z : {P // Good s t P} => z.val) eq) ⟨b,h⟩
      change ((code i).testBit b=true)=((code j).testBit b=true) at e
      cases a : (code i).testBit b <;> cases k : (code j).testBit b <;> simp_all
    · have le : 2^n≤2^b := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (all _ (mem i)).1 le),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (all _ (mem j)).1 le)]
  apply Fin.ext
  have e := congrArg (fun d => ds.idxOf d) same
  unfold code at e; rwa [nd.idxOf_getElem,nd.idxOf_getElem] at e

structure Base where
  s : Nat
  t : Nat
  masks : List Nat
deriving Inhabited
structure Ref where
  idx : Nat
  c : Nat
  inv : Nat
deriving Inhabited
structure Row where
  c : Nat
  inv : Nat
  refs : Array Ref
deriving Inhabited
structure Book where
  bases : Array Base
  rows : Array Row
def BaseOK (n : Nat) (b : Base) := b.masks.Nodup ∧ 17≤b.masks.length ∧ ∀ d,d∈b.masks → CycleAudit.Good n b.s b.t d
instance (n b) : Decidable (BaseOK n b) := by unfold BaseOK; infer_instance
def GapOK (n d : Nat) (row : Row) := row.c*row.inv%n=1 ∧ 15≤row.c*d%n ∧ row.c*d%n+15≤n
instance (n d row) : Decidable (GapOK n d row) := by unfold GapOK; infer_instance
def RefOK (n d s : Nat) (b : Book) (row : Row) :=
  let r := row.refs[s]?.getD default
  let B := b.bases[r.idx]?.getD default
  r.idx<b.bases.size ∧ r.c*r.inv%n=1 ∧
    ((r.c*s%n=B.s ∧ r.c*(s+d)%n=B.t) ∨ (r.c*s%n=B.t ∧ r.c*(s+d)%n=B.s))
instance (n d s b row) : Decidable (RefOK n d s b row) := by unfold RefOK; infer_instance
def Checked (n : Nat) (b : Book) :=
  (∀ i : Fin b.bases.size,BaseOK n b.bases[i.val]) ∧
  ∀ d : Fin n,0<d.val →
    let row := b.rows[d.val]?.getD default
    GapOK n d.val row ∨ ∀ s : Fin (n-d.val),0<s.val → RefOK n d.val s.val b row
instance (n b) : Decidable (Checked n b) := by unfold Checked; infer_instance

theorem checked_enough (n : Nat) (wide : 16≤n) (b : Book) (ok : Checked n b) : Enough n := by
  intro s t ns lt
  let d : Fin n := ⟨t.val-s.val,by have := t.isLt; omega⟩
  have dp : 0<d.val := by change 0<t.val-s.val; omega
  have add : s.val+d.val=t.val := by change s.val+(t.val-s.val)=_; omega
  let row := b.rows[d.val]?.getD default
  rcases ok.2 d dp with G|R
  · obtain ⟨unit,lower,upper⟩ := G
    apply unscale n (by omega) row.c row.inv unit
    let f := mulMap n (by omega : 0<n) row.c
    have fi : Function.Injective f := fun {x y} eq => by
      have e := congrArg (mulMap n (by omega) row.inv) eq
      exact (inv_mul n (by omega) row.c row.inv unit x).symm.trans (e.trans (inv_mul n (by omega) row.c row.inv unit y))
    let zero : Fin n := ⟨0,by omega⟩
    have fz : f zero=zero := by apply Fin.ext; simp [f,mulMap,num,zero]
    have positive (x : Fin n) (pos : 0<x.val) : 0<(f x).val := by
      apply Nat.pos_of_ne_zero; intro e
      have q : f x=f zero := by rw [fz]; exact Fin.ext e
      have eq := congrArg Fin.val (fi q); change x.val=0 at eq; omega
    apply gap n wide (f s) (f t) (positive s ns) (positive t (by omega))
      (fun e => by have := congrArg Fin.val (fi e); omega) (row.c*d.val%n) lower upper
    apply Fin.ext
    simp only [f,mulMap,num,Fin.val_add,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod]
    rw [← Nat.mul_add,add]
  · let i : Fin (n-d.val) := ⟨s.val,by have := t.isLt; omega⟩
    let r := row.refs[s.val]?.getD default
    let B := b.bases[r.idx]?.getD default
    obtain ⟨ib,unit,matchPair⟩ := R i ns
    have idx : r.idx<b.bases.size := ib
    have base : BaseOK n B := by
      have e : B=b.bases[r.idx] := by simp [B,Array.getElem?_eq_getElem idx]
      rw [e]; exact ok.1 ⟨r.idx,idx⟩
    apply unscale n (by omega) r.c r.inv unit
    let p := mulMap n (by omega : 0<n) r.c s
    let q := mulMap n (by omega : 0<n) r.c t
    change (r.c*s.val%n=B.s ∧ r.c*(s.val+d.val)%n=B.t) ∨
      (r.c*s.val%n=B.t ∧ r.c*(s.val+d.val)%n=B.s) at matchPair
    rw [add] at matchPair
    rcases matchPair with ⟨ps,qt⟩|⟨pt,qs⟩
    · apply from_masks p q B.masks base.1 base.2.1
      change ∀ d,d∈B.masks → CycleAudit.Good n (r.c*s.val%n) (r.c*t.val%n) d
      rw [ps,qt]; exact base.2.2
    · apply flip_steps p q
      apply from_masks q p B.masks base.1 base.2.1
      change ∀ d,d∈B.masks → CycleAudit.Good n (r.c*t.val%n) (r.c*s.val%n) d
      rw [pt,qs]; exact base.2.2
#print axioms checked_enough
end CycleTransfer
