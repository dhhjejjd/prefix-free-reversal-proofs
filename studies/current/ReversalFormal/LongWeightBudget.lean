import ReversalFormal.ThreeMissingFull
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace ReversalFormal.ExitObstructions
open scoped Pointwise
open ReversalFormal.TopBand
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

noncomputable def longWeight (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) : Nat :=
  (longOccupied D F p h (fun z => X z.val)).card

theorem longWeight_shift (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (n : ℕ) :
    longWeight D F p h (fun z => X ((p^n) z))=longWeight D F p h X := by
  classical
  unfold longWeight
  rw [longOccupied_shift,Finset.card_vadd_finset]

theorem longWeight_le (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) : longWeight D F p h X≤cyclePeriod p h := by
  classical
  have N := Finset.card_le_univ (longOccupied D F p h (fun z => X z.val))
  simpa [longWeight,ZMod.card] using N

theorem longWeight_lt_of_hole (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (hole : ∃ z : PairOrbits.Points p h, X z.val=false) :
    longWeight D F p h X<cyclePeriod p h := by
  classical
  obtain ⟨z,sz⟩ := hole
  let c := PairOrbits.pointCoordinates p h
  have J : c z∉longOccupied D F p h (fun z => X z.val) := by simp [longOccupied,sz,c]
  have hsub : longOccupied D F p h (fun z => X z.val) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,fun E => J (E ▸ Finset.mem_univ _)⟩
  simpa [longWeight,ZMod.card] using Finset.card_lt_card hsub

theorem longWeight_hole_of_lt (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (N : longWeight D F p h X<cyclePeriod p h) :
    ∃ z : PairOrbits.Points p h, X z.val=false := by
  classical
  by_contra! H
  let c := PairOrbits.pointCoordinates p h
  have full (z : PairOrbits.Points p h) : X z.val=true := by cases E : X z.val <;> simp_all
  have eq : longOccupied D F p h (fun z => X z.val)=Finset.univ := by
    ext z
    simp [longOccupied,full]
  unfold longWeight at N
  rw [eq,Finset.card_univ,ZMod.card] at N
  exact (Nat.lt_irrefl _) N

private theorem weighted_budget {M : Type*} [Finite M] {n : ℕ}
    (weight : M→Nat) (f : (i : Fin n) → Type*) [∀ i, Finite (f i)]
    (maps : (i : Fin n) → f i → M) (inject : ∀ i, Function.Injective (maps i))
    (keys : Fin n → Nat) (distinct : Function.Injective keys)
    (values : ∀ i x, weight (maps i x)=keys i) :
    (∑ i, Nat.card (f i))≤Nat.card M := by
  let F : (Σ i, f i) → M := fun x => maps x.1 x.2
  have inj : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨j,y⟩ E
    have J : keys i=keys j := (values i x).symm.trans ((congrArg weight E).trans (values j y))
    have ij := distinct J
    subst j
    have e : maps i x=maps i y := E
    exact congrArg (Sigma.mk i) (inject i e)
  simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective F inj

/-- Sum any distinct long weights, including the independent class of masks
whose entire exit cycle is occupied. -/
theorem long_multi_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 2≤Nat.card (PairOrbits.Points p h))
    {n : ℕ} (X : Fin n→Mask (F.CoreState D)) (miss : ∀ i, ¬F.CoreHit D (X i))
    (small : ∀ i, longWeight D F p h (X i)<cyclePeriod p h)
    (uniq : Function.Injective (fun i => longWeight D F p h (X i))) :
    (∑ i, Nat.card (longShiftMasks D F p h (X i)))+2^Nat.card (Outside p h) ≤ F.deficit D := by
  classical
  let R := Outside p h
  letI : Fintype R := Fintype.ofFinite _
  let K := cyclePeriod p h
  let B := {x : F.Missing D // longWeight D F p h x.val<K}
  let C := {x : F.Missing D // ¬longWeight D F p h x.val<K}
  let C0 : Mask R → C := fun W =>
    ⟨⟨fillCycle D F p h W,all_full_cycle_absent D F a p hp h he hl W⟩,by
      intro H
      obtain ⟨z,E⟩ := longWeight_hole_of_lt D F p h _ H
      simp [fillCycle,z.prop] at E⟩
  have Ci : Function.Injective C0 := fun x y E =>
    fillCycle_injective D F p h (congrArg (fun q : C => q.val.val) E)
  let A (i : Fin n) := longShiftMasks D F p h (X i)
  have repr (i : Fin n) (u : A i) : ∃ j : ℕ,
      (fun z : PairOrbits.Points p h => X i ((p^j) z.val))=u.val := u.prop
  let j (i : Fin n) (u : A i) := Classical.choose (repr i u)
  have js (i : Fin n) (u : A i) :
      (fun z : PairOrbits.Points p h => X i ((p^(j i u)) z.val))=u.val :=
    Classical.choose_spec (repr i u)
  let maps (i : Fin n) (u : A i) : B :=
    ⟨⟨fun z => X i ((p^(j i u)) z),(coreMissing_pow_iff D F a p hp _ _).2 (miss i)⟩,by
      change longWeight D F p h (fun z => X i ((p^(j i u)) z))<K
      rw [longWeight_shift]
      exact small i⟩
  have inj (i : Fin n) : Function.Injective (maps i) := by
    intro u v E
    apply Subtype.ext
    rw [←js i u,←js i v]
    funext z
    exact congrFun (congrArg (fun r : B => r.val.val) E) z.val
  have keys (i : Fin n) (u : A i) :
      longWeight D F p h (maps i u).val.val=longWeight D F p h (X i) :=
    longWeight_shift D F p h (X i) _
  have H := weighted_budget (fun z : B => longWeight D F p h z.val.val)
    (fun i => ↥(A i)) maps inj _ uniq keys
  have H' := Nat.card_le_card_of_injective C0 Ci
  rw [Nat.card_fun] at H'
  have sum := Nat.card_congr (Equiv.sumCompl (fun z : F.Missing D => longWeight D F p h z.val<K))
  rw [Nat.card_sum] at sum
  change Nat.card B+Nat.card C=F.deficit D at sum
  have H'' : 2^Nat.card R≤Nat.card C := by simpa using H'
  exact (Nat.add_le_add H H'').trans_eq sum

theorem long_two_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 2≤Nat.card (PairOrbits.Points p h))
    (X Y : Mask (F.CoreState D)) (mx : ¬F.CoreHit D X) (my : ¬F.CoreHit D Y)
    (wx : longWeight D F p h X<cyclePeriod p h) (wy : longWeight D F p h Y<cyclePeriod p h)
    (ne : longWeight D F p h X≠longWeight D F p h Y) :
    Nat.card (longShiftMasks D F p h X)+Nat.card (longShiftMasks D F p h Y)+
      2^Nat.card (Outside p h) ≤ F.deficit D := by
  let f : Fin 2→Mask (F.CoreState D) := ![X,Y]
  have a1 : ∀ i : Fin 2, ¬F.CoreHit D (f i) := by intro i; fin_cases i <;> assumption
  have a2 : ∀ i : Fin 2, longWeight D F p h (f i)<cyclePeriod p h := by
    intro i; fin_cases i <;> assumption
  have a3 : Function.Injective (fun i => longWeight D F p h (f i)) := by
    intro i j J
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne J).elim
    · exact (ne J.symm).elim
    · rfl
  simpa [Fin.sum_univ_two,f] using long_multi_budget D F a p hp h he hl f a1 a2 a3

theorem long_three_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 2≤Nat.card (PairOrbits.Points p h))
    (X Y Z : Mask (F.CoreState D)) (mx : ¬F.CoreHit D X) (my : ¬F.CoreHit D Y) (mz : ¬F.CoreHit D Z)
    (wx : longWeight D F p h X<cyclePeriod p h) (wy : longWeight D F p h Y<cyclePeriod p h)
    (wz : longWeight D F p h Z<cyclePeriod p h)
    (xy : longWeight D F p h X≠longWeight D F p h Y)
    (xz : longWeight D F p h X≠longWeight D F p h Z)
    (yz : longWeight D F p h Y≠longWeight D F p h Z) :
    Nat.card (longShiftMasks D F p h X)+Nat.card (longShiftMasks D F p h Y)+
      Nat.card (longShiftMasks D F p h Z)+2^Nat.card (Outside p h) ≤ F.deficit D := by
  let f : Fin 3→Mask (F.CoreState D) := ![X,Y,Z]
  have a1 : ∀ i : Fin 3, ¬F.CoreHit D (f i) := by intro i; fin_cases i <;> assumption
  have a2 : ∀ i : Fin 3, longWeight D F p h (f i)<cyclePeriod p h := by
    intro i; fin_cases i <;> assumption
  have a3 : Function.Injective (fun i => longWeight D F p h (f i)) := by
    intro i j J
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (xy J).elim
    | exact (xy J.symm).elim
    | exact (xz J).elim
    | exact (xz J.symm).elim
    | exact (yz J).elim
    | exact (yz J.symm).elim
  simpa [Fin.sum_univ_succ,Fin.sum_univ_two,f,Nat.add_assoc] using
    long_multi_budget D F a p hp h he hl f a1 a2 a3

end ReversalFormal.ExitObstructions
