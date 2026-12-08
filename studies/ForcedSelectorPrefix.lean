import ReversalFormal.SharpGapReduction

namespace ForcedSelectorPrefix
open SelectorCollisionRepair SelectorIdealArithmetic SelectorPerturbation
open scoped BigOperators

theorem overlap_added (S T P : Finset ℕ) (h : T⊆S∪P) (d : ℕ) :
    (overlap T d).card ≤ (overlap S d).card+2*P.card := by
  let R := (overlap T d).filter (fun i => i+d∈P)
  have bound : R.card≤P.card := by
    apply Finset.card_le_card_of_injOn (fun i => i+d)
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
  have sub : overlap T d ⊆ (overlap S d ∪ P) ∪ R := by
    intro x hx
    obtain ⟨hx',hd⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (h hx') with l|p
    · rcases Finset.mem_union.mp (h hd) with r|q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l,r⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,q⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ p)
  have a := Finset.card_le_card sub
  have b := Finset.card_union_le (overlap S d ∪ P) R
  have c := Finset.card_union_le (overlap S d) P
  omega

theorem force_prefix (S : Finset ℕ) (N w b : ℕ) (hS : S⊆Finset.range N)
    (hcard : S.card=w) (hw : w≤N) (hb : b≤w) :
    ∃ T⊆Finset.range N, T.card=w ∧ Finset.range b⊆T ∧
      ∀ d, (overlap T d).card≤(overlap S d).card+2*b := by
  let P := Finset.range b
  have ps : P⊆Finset.range N := Finset.range_mono (hb.trans hw)
  have bnd : w-b≤(S\P).card := by
    have H := Finset.card_sdiff_add_card_inter S P
    have := Finset.card_le_card (Finset.inter_subset_right (s₁:=S) (s₂:=P))
    have cp : P.card=b := Finset.card_range b
    omega
  obtain ⟨U,sub,c⟩ := Finset.exists_subset_card_eq bnd
  have s : U⊆S := sub.trans Finset.sdiff_subset
  have dis : Disjoint P U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact (Finset.mem_sdiff.mp (sub hu)).2 hx
  refine ⟨P∪U,Finset.union_subset ps (s.trans hS),?_,Finset.subset_union_left,?_⟩
  · rw [Finset.card_union_of_disjoint dis,c]
    simp only [P,Finset.card_range]
    omega
  · intro d
    have ss : P∪U⊆S∪P := Finset.union_subset Finset.subset_union_right (s.trans Finset.subset_union_left)
    simpa [P] using overlap_added S (P∪U) P ss d

theorem ordered_prefix {T : Finset ℕ} {w b : ℕ} (card : T.card=w)
    (anchor : Finset.range b⊆T) (i : Fin w) (hi : i.val<b) :
    T.orderEmbOfFin card i=i.val := by
  let e := T.orderEmbOfFin card
  have hit (z : ℕ) (hz : z<b) : ∃ j, e j=z := by
    have m := anchor (Finset.mem_range.mpr hz)
    have H : z∈Set.range e := by
      change z∈Set.range (T.orderEmbOfFin card)
      rwa [Finset.range_orderEmbOfFin]
    exact H
  have mono := e.strictMono
  have lower (j : Fin w) : j.val≤e j := by
    let jv := j.val
    have JT : jv<w := j.isLt
    have H (k : ℕ) (hk : k<w) : k≤e ⟨k,hk⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have K : k<w := by omega
        have le := ih K
        have l := mono (show (⟨k,K⟩:Fin w)<⟨k+1,hk⟩ by exact Nat.lt_succ_self _)
        omega
    exact H jv JT
  have all (n : ℕ) (hn : n<b) (hw : n<w) : e ⟨n,hw⟩=n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨j,hj⟩ := hit n hn
      have J := lower j
      have le : j.val≤n := by omega
      have eq : j.val=n := by
        by_contra! ne
        have H := ih j.val (by omega) (by omega) j.isLt
        exact ne (H.symm.trans hj)
      have E : j=(⟨n,hw⟩ : Fin w) := Fin.ext eq
      simpa [E] using hj
  exact all i.val hi i.isLt

end ForcedSelectorPrefix
#print axioms ForcedSelectorPrefix.force_prefix
#print axioms ForcedSelectorPrefix.ordered_prefix
