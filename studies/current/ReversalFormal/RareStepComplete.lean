import ReversalFormal.GapMain

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

theorem normalized_rare_count {m : Nat} [NeZero m] (hm : 17≤m)
    (t : ZMod m) (hne : (1 : ZMod m)≠t) (w : List Bool)
    (h : Shortest (stepPair 1 t) w) (hu : 0<w.count false) (hv : w.count true=1) :
    m+12 ≤ Nat.card (CircularCuts (1 : ZMod m) t) := by
  rcases normalized_rare_structure hm t hne w h hu hv with H|⟨b,hlb,hub,hm1,H⟩|⟨hm2,H⟩
  · exact H
  · have B := unit_gap_count b hm ⟨hlb,hub⟩ hm1
    have T := scale_type_lower 1 t 1 (b : ZMod m) H
    exact (by omega : m+12≤2*m+1).trans (B.trans T)
  · have B := two_three_gap_count hm hm2
    have T := scale_type_lower 1 t 2 3 H
    exact (by omega : m+12≤2*m+1).trans (B.trans T)

theorem weight_scale {m : Nat} (u s t : ZMod m) (w : List Bool) :
    weight (stepPair (u*s) (u*t)) w = u * weight (stepPair s t) w := by
  induction w with
  | nil => simp [weight]
  | cons b w ih =>
    have hh : stepPair (u*s) (u*t) b + weight (stepPair (u*s) (u*t)) w =
        u * (stepPair s t b + weight (stepPair s t) w) := by
      rw [ih,mul_add]
      cases b <;> rfl
    exact hh

theorem shortest_scale {m : Nat} (u v s t : ZMod m) (e : v*u=1) (w : List Bool)
    (h : Shortest (stepPair s t) w) : Shortest (stepPair (u*s) (u*t)) w := by
  refine ⟨h.positive,by rw [weight_scale,h.returns,mul_zero],?_⟩
  intro z hn H
  rw [weight_scale] at H
  have T := congrArg (fun k => v*k) H
  change v*(u*weight (stepPair s t) z) = v*0 at T
  rw [←mul_assoc,e,one_mul,mul_zero] at T
  exact h.minimal z hn T

theorem rare_repeated_step_invertible {m : Nat} (s t : ZMod m)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (w : List Bool) (h : Shortest (stepPair s t) w) (hv : w.count true=1) :
    ∃ v : ZMod m, v*s=1 := by
  have hmem : t∈AddSubgroup.zmultiples s := by
    rw [rare_relation s t w h hv]
    exact (AddSubgroup.zmultiples s).neg_mem
      ((AddSubgroup.zmultiples s).nsmul_mem (AddSubgroup.mem_zmultiples s) _)
  have H : AddSubgroup.closure ({s,t} : Set (ZMod m)) ≤ AddSubgroup.zmultiples s := by
    apply (AddSubgroup.closure_le _).2
    rw [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨AddSubgroup.mem_zmultiples s,hmem⟩
  rw [gen] at H
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (H (AddSubgroup.mem_top 1))
  exact ⟨j,(zsmul_eq_mul s j).symm.trans hj⟩

theorem rare_generated_count {m : Nat} [NeZero m] (hm : 17≤m)
    (s t : ZMod m) (hne : s≠t)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (w : List Bool) (h : Shortest (stepPair s t) w) (hu : 0<w.count false)
    (hv : w.count true=1) :
    m+12 ≤ Nat.card (CircularCuts s t) := by
  obtain ⟨v,E⟩ := rare_repeated_step_invertible s t gen w h hv
  have E' : s*v=1 := (mul_comm s v).trans E
  have T := shortest_scale v s s t E' w h
  rw [E] at T
  have n : (1 : ZMod m)≠v*t := by
    intro e
    have H := congrArg (fun x => s*x) (E.trans e)
    change s*(v*s)=s*(v*t) at H
    rw [←mul_assoc,←mul_assoc,E',one_mul,one_mul] at H
    exact hne H
  have L := normalized_rare_count hm (v*t) n w T hu hv
  have R := circular_scale_lower 1 (v*t) s v E
  rw [mul_one,←mul_assoc,E',one_mul] at R
  exact L.trans R

/-- The sharp bound is now closed for every generating pair with a mixed
shortest return, including either label occurring exactly once. -/
theorem generated_mixed_count {m : Nat} [NeZero m] (hm : 17≤m)
    (s t : ZMod m) (hne : s≠t)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 0<w.count false) (hv : 0<w.count true) :
    m+12 ≤ Nat.card (CircularCuts s t) := by
  by_cases hr : w.count true=1
  · exact rare_generated_count hm s t hne gen w h hu hr
  by_cases hl : w.count false=1
  · have E : ({t,s} : Set (ZMod m))={s,t} := by ext z; simp [or_comm]
    have gen' : AddSubgroup.closure ({t,s} : Set (ZMod m))=⊤ := by simpa only [E] using gen
    have H := rare_generated_count hm t s hne.symm gen' (w.map (!·))
      (shortest_swapped s t w h) (by simpa [count_swap_labels] using hv)
      (by simpa [count_swap_labels] using hl)
    rwa [Nat.card_congr (circularSwap t s)] at H
  · exact no_exceptions_two_mixed hm s t hne w h (by omega) (by omega)

end ReversalFormal.ShortestCircular
