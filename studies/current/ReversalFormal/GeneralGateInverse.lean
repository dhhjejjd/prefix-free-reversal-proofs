import ReversalFormal.GeneralUpper
import ReversalFormal.GatePredecessor

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj turn_start)
open ReversalFormal.ExitObstructions (occupied mem_occupied)

def standardSpec (l d : ℕ) (hl : 0<l) : Spec l d where
  pivot := ⟨1, by omega⟩
  pivot_ne_zero := by intro e; have := congrArg Fin.val e; contradiction
  perm := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  fixes_zero := rfl

def Retained (h : L l) (s : S d) (x : Pos l d m) : Prop :=
  Core x ∧ x≠.long h ∧ x≠.short s

theorem iso_inj (e : ProofIso A B) : Function.Injective e.toFun :=
  fun x y E => (e.left_inv x).symm.trans ((congrArg e.invFun E).trans (e.left_inv y))

theorem base_long_incoming (P : Spec l d) (x : Pos l d m) (u : L l)
    (hx : Retained 0 (dup l d) x) (E : gate P x=.long u) :
    (x=.long (P.perm.invFun u) ∧ u≠P.perm.toFun P.pivot) ∨
      (x=.short 0 ∧ u=P.perm.toFun P.pivot) := by
  cases x with
  | long z =>
    have nz : z≠0 := fun h => hx.2.1 (congrArg Pos.long h)
    by_cases zp : z=P.pivot
    · simp [gate,nz,zp,P.pivot_ne_zero] at E
    · have K : P.perm.toFun z=u := by simpa [gate,nz,zp] using E
      refine Or.inl ⟨congrArg Pos.long ((P.perm.left_inv z).symm.trans (congrArg P.perm.invFun K)),?_⟩
      exact fun H => zp (iso_inj P.perm (K.trans H))
  | short z =>
    have nd : z≠dup l d := fun h => hx.2.2 (congrArg Pos.short h)
    by_cases nz : z=0
    · subst z
      exact Or.inr ⟨rfl,(by simpa [gate] using E : P.perm.toFun P.pivot=u).symm⟩
    · rw [gate,if_neg (fun h : z=0 ∨ z=dup l d => h.elim nz nd)] at E
      by_cases ns : z=splice l d
      · rw [if_pos ns] at E
        by_cases hm : 0<m <;> simp [chainHead,hm] at E
      · rw [if_neg ns] at E
        contradiction
  | chain i =>
    by_cases hi : i.val+1<m <;> simp [gate,nextChain,hi] at E
  | finish | dead => simp [gate] at E

private theorem chain_incoming_unique (P : Spec l d) (x : Pos l d m) (i : Fin m)
    (E : gate P x=.chain i) :
    (i.val=0 ∧ x=.short (splice l d)) ∨
      (∃ u : Fin m, x=.chain u ∧ u.val+1=i.val) := by
  cases x with
  | long z =>
    by_cases h : z=0 <;> by_cases p : z=P.pivot <;> simp [gate,h,p,P.pivot_ne_zero] at E
  | short z =>
    by_cases h : z=0 ∨ z=dup l d
    · simp [gate,h] at E
    · rw [gate,if_neg h] at E
      by_cases s : z=splice l d
      · have hm : 0<m := Nat.zero_lt_of_lt i.isLt
        rw [if_pos s] at E
        have e : (⟨0,hm⟩ : Fin m)=i := by simpa [chainHead,hm] using E
        exact Or.inl ⟨(congrArg Fin.val e).symm,congrArg Pos.short s⟩
      · rw [if_neg s] at E
        contradiction
  | chain z =>
    by_cases h : z.val+1<m
    · have e : (⟨z.val+1,h⟩ : Fin m)=i := by simpa [gate,nextChain,h] using E
      exact Or.inr ⟨z,rfl,congrArg Fin.val e⟩
    · simp [gate,nextChain,h] at E
  | finish | dead => simp [gate] at E

private theorem short_zero_incoming (P : Spec l d) (hd : 3*q l d≤d+1) (x : Pos l d m)
    (E : gate P x=.short (turn 0 (tau d))) : x=.long P.pivot := by
  obtain ⟨_,_,_,hw,_⟩ := basic_distinct hd
  have turn0 (z : S d) : turn z (tau d)=turn 0 (tau d) ↔ z=0 :=
    ⟨turn_inj _,congrArg (fun z => turn z (tau d))⟩
  have spl : (turn (0 : S d) (offset l d+tau d))≠turn 0 (tau d) := by
    rw [←turn_add]
    exact fun e => hw ((turn0 _).1 e)
  cases x with
  | long z =>
    by_cases h : z=0 <;> by_cases p : z=P.pivot <;> simp_all [gate]
  | short z =>
    by_cases h : z=0 ∨ z=dup l d
    · simp [gate,h] at E
    · rw [gate,if_neg h] at E
      by_cases s : z=splice l d
      · rw [if_pos s] at E
        by_cases hm : 0<m <;> simp [chainHead,hm,spl] at E
      · rw [if_neg s] at E
        exact (h (Or.inl ((turn0 _).1 (Pos.short.inj E)))).elim
  | chain z =>
    by_cases h : z.val+1<m <;> simp [gate,nextChain,h,spl] at E
  | finish | dead => simp [gate] at E

theorem base_retained_core (P : Spec l d) (x : Pos l d m) (H : Retained 0 (dup l d) x) :
    Core (gate P x) := by
  cases x with
  | long z =>
    have nz : z≠0 := fun h => H.2.1 (congrArg Pos.long h)
    by_cases zp : z=P.pivot <;> simp [gate,nz,zp,P.pivot_ne_zero,Core]
  | short z =>
    by_cases h : z=0 ∨ z=dup l d
    · simp [gate,h,Core]
    · rw [gate,if_neg h]
      by_cases s : z=splice l d
      · rw [if_pos s]
        by_cases hm : 0<m <;> simp [chainHead,hm,Core]
      · rw [if_neg s]
        simp [Core]
  | chain z =>
    by_cases h : z.val+1<m <;> simp [gate,nextChain,h,Core]
  | finish | dead => simp [Retained,Core] at H

theorem base_retained_inj (P : Spec l d) (hd : 3*q l d≤d+1)
    (x y : Pos l d m) (hx : Retained 0 (dup l d) x) (hy : Retained 0 (dup l d) y)
    (E : gate P x=gate P y) : x=y := by
  have cx := base_retained_core P x hx
  cases K : gate P x with
  | long u =>
    have Y := E.symm.trans K
    rcases base_long_incoming P x u hx K with ⟨a,na⟩|⟨a,na⟩ <;>
      rcases base_long_incoming P y u hy Y with ⟨b,nb⟩|⟨b,nb⟩
    · exact a.trans b.symm
    · exact (na nb).elim
    · exact (nb na).elim
    · exact a.trans b.symm
  | short w =>
    let f (z : S d) := turn z (tau d)
    have ft : Function.Surjective f := Finite.surjective_of_injective (fun _ _ E => turn_inj _ E)
    obtain ⟨u,U⟩ := ft w
    change turn u (tau d)=w at U
    rw [←U] at K
    have Y := E.symm.trans K
    by_cases eu : u=0
    · subst u
      exact (short_zero_incoming P hd x K).trans (short_zero_incoming P hd y Y).symm
    · exact ((gate_short_incoming P m hd u eu x).1 K).2.trans
        ((gate_short_incoming P m hd u eu y).1 Y).2.symm
  | chain i =>
    have Y := E.symm.trans K
    rcases chain_incoming_unique P x i K with ⟨a,b⟩|⟨s,b,c⟩ <;>
      rcases chain_incoming_unique P y i Y with ⟨d,e⟩|⟨t,d,e⟩
    · exact b.trans e.symm
    · omega
    · omega
    · exact b.trans ((congrArg Pos.chain (Fin.ext (by omega : s.val=t.val))).trans d.symm)
  | finish => exact (cx.1 K).elim
  | dead => exact (cx.2 K).elim

theorem coreTurn_inj (k : ℕ) : Function.Injective (coreTurn (l:=l) (d:=d) (m:=m) k) := by
  intro x y E
  cases x <;> cases y <;> simp_all [coreTurn] <;> exact turn_inj k E

theorem retained_move (h : L l) (j : S d) (x : Pos l d m) {k : ℕ}
    (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (hx : Retained h (turn j (q l d)) x) :
    Retained 0 (dup l d) (coreTurn (Nat.lcm (l+1) (d+1)-k) x) := by
  obtain ⟨_,el⟩ := turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) hk lh
  obtain ⟨_,es⟩ := turn_anchor j (Nat.dvd_lcm_right (l+1) (d+1)) hk sj
  have A : turn (dup l d) k=turn j (q l d) := by
    rw [←sj,turn_add,turn_add]
    exact congrArg (turn (0:S d)) (Nat.add_comm _ _)
  refine ⟨coreTurn_core x _ hx.1,?_,?_⟩
  · cases x <;> simp_all [coreTurn,el,Retained]
  · cases x <;> simp_all [coreTurn,es,Retained]

theorem retained_coreGate_core (P : Spec l d) (h : L l) (j : S d) (x : Pos l d m)
    {k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (hx : Retained h (turn j (q l d)) x) : Core (coreGate P k x) :=
  coreTurn_core _ _ (base_retained_core P _ (retained_move h j x hk lh sj hx))

theorem retained_coreGate_inj (P : Spec l d) (hd : 3*q l d≤d+1) (h : L l) (j : S d)
    {k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (x y : Pos l d m) (hx : Retained h (turn j (q l d)) x) (hy : Retained h (turn j (q l d)) y)
    (E : coreGate P k x=coreGate P k y) : x=y := by
  apply coreTurn_inj (Nat.lcm (l+1) (d+1)-k)
  exact base_retained_inj P hd _ _ (retained_move h j x hk lh sj hx)
    (retained_move h j y hk lh sj hy) (coreTurn_inj k E)

end ReversalFormal.GeneralGates
