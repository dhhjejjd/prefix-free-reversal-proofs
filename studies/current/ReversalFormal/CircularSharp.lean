import ReversalFormal.EvenUnitSharp
import ReversalFormal.PureTwoFull
import ReversalFormal.OutsideNonemptyMerge
import ReversalFormal.RareStepComplete

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

private theorem index_card_eq {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m)) :
    Nat.card H * H.index=m := by
  simpa [Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card] using H.card_mul_index

private theorem qorder {m : Nat} [NeZero m] (s t : ZMod m)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤) :
    addOrderOf (qMap (AddSubgroup.zmultiples s) t)=(AddSubgroup.zmultiples s).index :=
  addOrderOf_eq_card_of_zmultiples_eq_top (quotient_generator s t gen)

private theorem generation_swap {m : Nat} (s t : ZMod m)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤) :
    AddSubgroup.closure ({t,s} : Set (ZMod m))=⊤ := by
  have E : ({t,s} : Set (ZMod m))={s,t} := by ext z; simp [or_comm]
  rwa [E]

private theorem qZero {m : Nat} [NeZero m] (s : ZMod m) :
    qMap (AddSubgroup.zmultiples s) s=0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples s)

private theorem exponential_sharp (n : Nat) (hn : 6≤n) : 2*n+11≤2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 6≤n
    · have B := ih h
      rw [pow_succ]
      omega
    · have e : n=5 := by omega
      subst n
      decide

private theorem pure_index_two_sharp {m : Nat} [NeZero m] (hm : 17≤m) (s t : ZMod m)
    (ht : t≠0) (hne : s≠t) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0))
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (idx : (AddSubgroup.zmultiples s).index=2) :
    m+12≤Nat.card (CircularCuts s t) := by
  have eM := index_card_eq (AddSubgroup.zmultiples s)
  rw [Nat.card_zmultiples,←pure_length_order s t n h,idx] at eM
  rcases pure_index_two_types s t n h gen idx with K|K|K
  · have T : addOrderOf t = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero K) with e|e
      · exact (ht (AddMonoid.addOrderOf_eq_one_iff.1 e)).elim
      · exact e
    let H := AddSubgroup.zmultiples t
    have d : Nat.card H=2 := (Nat.card_zmultiples t).trans T
    have m2 := index_card_eq H
    rw [d] at m2
    have E := pure_two_full H t s ht (qZero t) (qorder t s (generation_swap s t gen))
      (by omega) (by omega)
    rwa [Nat.card_congr (circularSwap t s)] at E
  · let H := AddSubgroup.zmultiples t
    have sh : s∈H := K ▸ H.nsmul_mem (AddSubgroup.mem_zmultiples t) 2
    have sub : AddSubgroup.closure ({s,t} : Set (ZMod m))≤H :=
      (AddSubgroup.closure_le H).2 (by rw [Set.insert_subset_iff,Set.singleton_subset_iff]; exact ⟨sh,AddSubgroup.mem_zmultiples t⟩)
    rw [gen] at sub
    obtain ⟨v,hv⟩ := AddSubgroup.mem_zmultiples_iff.1 (sub (AddSubgroup.mem_top 1))
    have vi : (v : ZMod m)*t=1 := (zsmul_eq_mul t v).symm.trans hv
    have sc : Scales s t 1 2 :=
      ⟨t,(v : ZMod m),vi,Or.inr ⟨by rw [mul_one],by rw [mul_two,←two_nsmul]; exact K.symm⟩⟩
    have h2 := even_unit_sharp (m:=m) (by omega) (by omega)
    exact (by omega : m+12≤2*m+1).trans (h2.trans (scale_type_lower s t 1 2 sc))
  · have δ : (t-s)+(t-s)=0 := by rw [sub_add_sub_comm,←two_nsmul,←two_nsmul,K,sub_self]
    have T := antipodal_count s t hne δ
    have e : m/2=n := by omega
    rw [e] at T
    have P := exponential_sharp n (by omega)
    omega

theorem generated_pure_sharp {m : Nat} [NeZero m] (hm : 17≤m) (s t : ZMod m)
    (hs : s≠0) (ht : t≠0) (hne : s≠t) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0))
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤) :
    m+12≤Nat.card (CircularCuts s t) := by
  let H := AddSubgroup.zmultiples s
  have L := index_card_eq H
  have hN : Nat.card H=n := (Nat.card_zmultiples s).trans (pure_length_order s t n h).symm
  have hS := qZero s
  have hT : qMap H t≠0 := fun e =>
    pure_other_not_in_span s t hne n h ((QuotientAddGroup.eq_zero_iff _).1 e)
  have o := qorder s t gen
  have idx : 2≤H.index := by
    by_contra! B
    have E : H.index=0 ∨ H.index=1 := by omega
    rcases E with E|E
    · rw [E,Nat.mul_zero] at L
      omega
    · exact hT (AddMonoid.addOrderOf_eq_one_iff.1 (o.trans E))
  by_cases i2 : H.index=2
  · exact pure_index_two_sharp hm s t ht hne n h gen i2
  have ht2 : qMap H t+qMap H t≠0 := by
    intro B
    have Q := Nat.le_of_dvd (by decide : 0<2)
      (addOrderOf_dvd_of_nsmul_eq_zero (x:=qMap H t) (by simpa [two_nsmul] using B))
    change addOrderOf (qMap (AddSubgroup.zmultiples s) t)≤2 at Q
    rw [o] at Q
    change H.index≤2 at Q
    omega
  by_cases small : n≤3
  · have d : 2≤n := by
      have ep : n≠0 := by intro e; rw [hN,e,Nat.zero_mul] at L; omega
      have e1 : n≠1 := by
        intro E
        exact hs (AddMonoid.addOrderOf_eq_one_iff.1 ((pure_length_order s t n h).symm.trans E))
      omega
    have g : 6≤H.index := by
      have B := Nat.mul_le_mul_right H.index small
      rw [←hN,L] at B
      omega
    exact pure_two_full H s t hs hS o g (by omega)
  · have Fn (j : Nat) (hj : 0<j) (hj' : j≤3) : j • s ≠ 0 := by
      intro E
      have B := Nat.le_of_dvd hj (addOrderOf_dvd_of_nsmul_eq_zero E)
      rw [←pure_length_order s t n h] at B
      omega
    have j2 : s+s≠0 := by simpa only [two_nsmul] using Fn 2 (by decide) (by decide)
    have j3 : (s+s)+s≠0 := by
      intro E
      apply Fn 3 (by decide) (by decide)
      calc
        (3 : Nat) • s = (2 : Nat) • s + s := succ_nsmul s 2
        _ = 0 := by rw [two_nsmul,E]
    exact pure_two_outliers H s t hs hS hT ht2 j2 j3 hm (by omega)

theorem circular_sharp_all {m : Nat} (hm : 17≤m) (s t : ZMod m)
    (hs : s≠0) (ht : t≠0) (hne : s≠t) :
    m+12≤Nat.card (CircularCuts s t) := by
  letI : NeZero m := ⟨by omega⟩
  by_cases gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤
  · obtain ⟨w,h⟩ := shortest_zmod_exists (by omega : 0<m) (stepPair s t)
    by_cases ht' : w.count true=0
    · have H := shortest_grouped_counts s t w h
      rw [ht'] at H
      exact generated_pure_sharp hm s t hs ht hne _ H gen
    by_cases hs' : w.count false=0
    · have H := shortest_grouped_counts t s _ (shortest_swapped s t w h)
      rw [count_swap_labels,count_swap_labels] at H
      simp only [Bool.not_false,Bool.not_true,hs'] at H
      have R := generated_pure_sharp hm t s ht hs hne.symm _ H (generation_swap s t gen)
      rwa [Nat.card_congr (circularSwap t s)] at R
    · exact generated_mixed_count hm s t hne gen w h (by omega) (by omega)
  · exact nonGenerating_sharp (by omega) s t hs ht hne gen

theorem circular_count_closed : CircularCountObligation :=
  ⟨fun _ s t h => circular_weaker_all h s t,fun _ s t h => circular_sharp_all h s t⟩

end ReversalFormal.ShortestCircular

namespace ReversalFormal.ExitObstructions
open ReversalFormal.ShortestCircular
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

/-- In the entire top deficit band, every merger lies off the exit cycle. -/
theorem all_mergers_outside (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val = D.step z.val a)
    (h x y : F.CoreState D) (he : exits D F (!a) = {h})
    (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h :=
  all_mergers_outside_from_circular_count D F circular_count_closed a p hp h x y he hne hm hk hd

end ReversalFormal.ExitObstructions
