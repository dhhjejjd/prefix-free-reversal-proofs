import ReversalFormal.PureIndexTwo
import ReversalFormal.NonGeneratingBounds

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

def evenUnit (x : Nat) : Prop := x=0 ∨ x=1 ∨ x=3 ∨ (4≤x ∧ x%2=0)
instance (x : Nat) : Decidable (evenUnit x) := by unfold evenUnit; infer_instance

private theorem evenUnit_valid (m x : Nat) (hm : 8≤m) (hmod : m%2=0)
    (hx : x<m) (h : evenUnit x) :
    evenUnit (wrap m x 1) ↔ ¬evenUnit (wrap m x 2) := by
  simp [evenUnit,wrap] at *
  split <;> split <;> omega

private theorem evenUnit_sig (m x : Nat) (hm : 8≤m) (hmod : m%2=0) (hx : x<m) :
    (evenUnit x ∧ evenUnit (wrap m x 1) ∧ evenUnit (wrap m x 3) ∧
      evenUnit (wrap m x 4)) ↔ x=0 := by
  simp [evenUnit,wrap] at *
  split <;> split <;> split <;> omega

theorem even_unit_weak {m : Nat} [NeZero m] (hm : 8≤m) (he : m%2=0) :
    m+1≤Nat.card (CircularCuts (1 : ZMod m) 2) := by
  let X := pattern (m:=m) evenUnit
  have V : CircularValid 1 2 X := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using pattern_valid (m:=m) (s:=1) (t:=2) evenUnit
      (by omega) (by omega) (evenUnit_valid m · hm he · ·)
  have E : signature [1,3,4] X={((0 : Nat) : ZMod m)} :=
    signature_single (m:=m) [1,3,4] _ 0 (by omega) (by simp <;> omega)
      (by intro x hx; simpa using evenUnit_sig m x hm he hx)
  have hp : X.Nonempty := ⟨0,(mem_pattern evenUnit 0).2 (by simp [evenUnit])⟩
  have h := count_from_translation_orbit 1 2 X V hp
  have h' := full_orbit X (free_of_signature [1,3,4] X _ E)
  omega

private theorem power_even_weak (q : Nat) (hq : 2≤q) : 2*q≤2^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases H : 2≤q
    · have h := ih H
      rw [pow_succ]
      omega
    · have e : q=1 := by omega
      subst q
      decide

private theorem swap_gen {m : Nat} (s t : ZMod m)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤) :
    AddSubgroup.closure ({t,s} : Set (ZMod m))=⊤ := by
  have E : ({t,s} : Set (ZMod m))={s,t} := by ext z; simp [or_comm]
  rwa [E]

private theorem pure_two_length_weak {m : Nat} [NeZero m] (hm : 7≤m) (s t : ZMod m)
    (hs : s≠0) (ht : t≠0) (hne : s≠t)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (n : Nat) (h : Shortest (stepPair s t) (grouped n 0))
    (idx : (AddSubgroup.zmultiples s).index=2) :
    m+1≤Nat.card (CircularCuts s t) := by
  have eM : m=n*2 := by
    have g := (AddSubgroup.zmultiples s).card_mul_index
    rw [idx,Nat.card_zmultiples,←pure_length_order s t n h,Nat.card_eq_fintype_card,ZMod.card] at g
    exact g.symm
  rcases pure_index_two_types s t n h gen idx with K|K|K
  · have T : addOrderOf t = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero K) with e|e
      · exact (ht (AddMonoid.addOrderOf_eq_one_iff.1 e)).elim
      · exact e
    have n2 : 2≤n := by omega
    have hV : Shortest (stepPair t s) (grouped 2 0) := by
      refine ⟨by decide,by simpa [grouped_weight] using K,?_⟩
      have V := shortest_swapped s t _ h
      intro u hu hz
      have H := V.minimal u hu hz
      simp only [List.length_map,grouped_len,Nat.add_zero] at H ⊢
      omega
    have hidx : 3≤(AddSubgroup.zmultiples t).index := by
      have g := (AddSubgroup.zmultiples t).card_mul_index
      rw [Nat.card_zmultiples,T,Nat.card_eq_fintype_card,ZMod.card] at g
      omega
    have main := pure_quotient_large_weak t s ht hne.symm 2 hV (swap_gen s t gen) hidx
    rwa [Nat.card_congr (circularSwap t s)] at main
  · let H := AddSubgroup.zmultiples t
    have sh : s∈H := K ▸ H.nsmul_mem (AddSubgroup.mem_zmultiples t) 2
    have sub : AddSubgroup.closure ({s,t} : Set (ZMod m))≤H :=
      (AddSubgroup.closure_le H).2 (by rw [Set.insert_subset_iff,Set.singleton_subset_iff]; exact ⟨sh,AddSubgroup.mem_zmultiples t⟩)
    rw [gen] at sub
    obtain ⟨v,hv⟩ := AddSubgroup.mem_zmultiples_iff.1 (sub (AddSubgroup.mem_top 1))
    have vi : (v : ZMod m)*t=1 := (zsmul_eq_mul t v).symm.trans hv
    have sc : Scales s t 1 2 :=
      ⟨t,(v : ZMod m),vi,Or.inr ⟨by rw [mul_one],by rw [mul_two,←two_nsmul]; exact K.symm⟩⟩
    exact (even_unit_weak (by omega) (by omega)).trans (scale_type_lower s t 1 2 sc)
  · have δ : (t-s)+(t-s)=0 := by rw [sub_add_sub_comm,←two_nsmul,←two_nsmul,K,sub_self]
    have T := antipodal_count s t hne δ
    have e : m/2=n := by omega
    rw [e] at T
    have P := power_even_weak n (by omega)
    omega

theorem generated_weaker {m : Nat} [NeZero m] (hm : 7≤m) (s t : ZMod m)
    (hs : s≠0) (ht : t≠0) (hne : s≠t)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤) :
    m+1≤Nat.card (CircularCuts s t) := by
  obtain ⟨w,h⟩ := shortest_zmod_exists (by omega : 0<m) (stepPair s t)
  have purely (a b : ZMod m) (hA : a≠0) (hAB : a≠b)
      (generation : AddSubgroup.closure ({a,b} : Set (ZMod m))=⊤) (n : Nat)
      (H : Shortest (stepPair a b) (grouped n 0)) : m+1≤Nat.card (CircularCuts a b) := by
    have hb : 2≤(AddSubgroup.zmultiples a).index := by
      have T := (AddSubgroup.zmultiples a).index_mul_card
      rw [Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card] at T
      have pos : (AddSubgroup.zmultiples a).index≠0 := by
        intro e; rw [e,zero_mul] at T; omega
      have ne : (AddSubgroup.zmultiples a).index≠1 := by
        intro e
        have not := pure_other_not_in_span a b hAB n H
        rw [AddSubgroup.index_eq_one.1 e] at not
        exact not (AddSubgroup.mem_top b)
      omega
    by_cases ix : (AddSubgroup.zmultiples a).index=2
    · exact pure_two_length_weak hm a b hA (fun e => by
        have z := pure_other_not_in_span a b hAB n H
        exact z (e.symm ▸ (AddSubgroup.zmultiples a).zero_mem))
        hAB generation n H ix
    · exact pure_quotient_large_weak a b hA hAB n H generation (by omega)
  by_cases ht' : w.count true=0
  · have H := shortest_grouped_counts s t w h
    rw [ht'] at H
    exact purely s t hs hne gen _ H
  by_cases hs' : w.count false=0
  · have H := shortest_grouped_counts t s _ (shortest_swapped s t w h)
    rw [count_swap_labels,count_swap_labels] at H
    simp only [Bool.not_false,Bool.not_true,hs'] at H
    have n := purely t s ht hne.symm (swap_gen s t gen) _ H
    rwa [Nat.card_congr (circularSwap t s)] at n
  · exact mixed_shortest_count s t hne w h (by omega) (by omega)

theorem nonGenerating_sharp {m : Nat} [NeZero m] (hm : 13≤m)
    (s t : ZMod m) (hs : s≠0) (ht : t≠0) (hne : s≠t)
    (ng : AddSubgroup.closure ({s,t} : Set (ZMod m))≠⊤) :
    m+12≤Nat.card (CircularCuts s t) :=
  nonGenerating_count_from_weaker s t hm hs ht hne ng (fun d u v hd hu hv huv gen => by
    letI : NeZero d := ⟨by omega⟩
    exact generated_weaker hd u v hu hv huv gen)

end ReversalFormal.ShortestCircular
