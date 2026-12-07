import ReversalFormal.RunChangeMarkers

namespace ReversalFormal.ShortestCircular
open scoped Pointwise
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

def interleave (u v : Nat) : List Bool := grouped u v ++ [false,true]

@[simp] theorem interleave_len (u v : Nat) : (interleave u v).length=u+v+2 := by
  simp [interleave]

theorem interleave_label (u v : Nat) (i : Fin (interleave u v).length) :
    (interleave u v)[i.val]=false ↔ i.val < u ∨ i.val = u+v := by
  have hlen : i.val < u+v+2 := by simpa only [interleave_len] using i.isLt
  unfold interleave
  by_cases h : i.val < u+v
  · have hi : i.val < (grouped u v).length := by simpa using h
    rw [List.getElem_append_left hi]
    have E := grouped_label u v ⟨i.val,hi⟩
    change (grouped u v)[i.val]=false ↔ i.val < u at E
    rw [E]
    omega
  · have hi : (grouped u v).length ≤ i.val := by simpa using Nat.le_of_not_gt h
    rw [List.getElem_append_right hi]
    have ec : i.val=u+v ∨ i.val=u+v+1 := by omega
    rcases ec with hc|hc
    · have z : i.val-(grouped u v).length=0 := by rw [grouped_len]; omega
      simp [z,hc]
    · have z : i.val-(grouped u v).length=1 := by rw [grouped_len]; omega
      simp only [z,List.getElem_cons_succ,List.getElem_cons_zero,reduceCtorEq,false_iff]
      omega

/-- The alternating four-run reordering marks precisely two transitions
from the first label to the second. -/
theorem interleave_marker_set {l : Nat} (s t : ZMod l) (hne : s≠t)
    (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (h : Shortest (stepPair s t) (interleave u v)) :
    markers s t (visited (stepPair s t) (interleave u v)) =
      {pos (stepPair s t) (interleave u v) (u-1),
       pos (stepPair s t) (interleave u v) (u+v)} := by
  classical
  let w := interleave u v
  have wl : w.length=u+v+2 := interleave_len u v
  let i : Fin w.length := ⟨u-1,by omega⟩
  let j : Fin w.length := ⟨u+v,by omega⟩
  have ne : i≠j := by
    intro e
    have e' := congrArg Fin.val e
    change u-1=u+v at e'
    omega
  have mk (k : Fin w.length) :
      pos (stepPair s t) w k.val ∈ markers s t (visited (stepPair s t) w) ↔
      k.val=u-1 ∨ k.val=u+v := by
    constructor
    · intro H
      have bf := marker_false s t hne w h k H
      have loc := (interleave_label u v k).1 bf
      rcases loc with loc|loc
      · let n : Fin w.length := ⟨k.val+1,by omega⟩
        have H' := ((marker_next_labels s t hne w h k n rfl).1 H).2
        have nloc : ¬ (n.val<u ∨ n.val=u+v) := by
          intro g
          rw [(interleave_label u v n).2 g] at H'
          contradiction
        change ¬ (k.val+1<u ∨ k.val+1=u+v) at nloc
        exact Or.inl (by omega)
      · exact Or.inr loc
    · intro loc
      have bf : w[k.val]=false := (interleave_label u v k).2 (by omega)
      let n : Fin w.length := ⟨k.val+1,by omega⟩
      have bn : w[n.val]≠false := by
        intro e
        have q := (interleave_label u v n).1 e
        change k.val+1<u ∨ k.val+1=u+v at q
        omega
      have bt : w[n.val]=true := by cases hB : w[n.val] <;> simp_all
      exact (marker_next_labels s t hne w h k n rfl).2 ⟨bf,bt⟩
  have E : markers s t (visited (stepPair s t) w) =
      {pos (stepPair s t) w i.val,pos (stepPair s t) w j.val} := by
    ext z
    constructor
    · intro e
      obtain ⟨k,hk⟩ := (mem_visited _ _ _).1 (Finset.mem_filter.1 e).1
      have H := (mk k).1 (hk ▸ e)
      rcases H with H|H
      · rw [←hk,H]
        exact Finset.mem_insert_self _ _
      · rw [←hk,H]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro e
      have hh := Finset.mem_insert.1 e
      rcases hh with rfl|hh
      · exact (mk i).2 (Or.inl rfl)
      · have ee := Finset.mem_singleton.1 hh
        rw [ee]
        exact (mk j).2 (Or.inr rfl)
  exact E

theorem interleave_two_markers {l : Nat} (s t : ZMod l) (hne : s≠t)
    (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (h : Shortest (stepPair s t) (interleave u v)) :
    (markers s t (visited (stepPair s t) (interleave u v))).card=2 := by
  classical
  rw [interleave_marker_set s t hne u v hu hv h]
  apply Finset.card_pair
  intro H
  let i : Fin (interleave u v).length := ⟨u-1,by rw [interleave_len]; omega⟩
  let j : Fin (interleave u v).length := ⟨u+v,by rw [interleave_len]; omega⟩
  have e : i=j := pos_injective _ _ h H
  have ee := congrArg Fin.val e
  change u-1=u+v at ee
  omega

theorem two_mixed_orbit_count {l : Nat} [NeZero l] (s t : ZMod l) (hne : s≠t)
    (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 2 ≤ w.count false) (hv : 2 ≤ w.count true) :
    l+1+(l+1)/2 ≤ Nat.card (CircularCuts s t) := by
  let u := w.count false
  let v := w.count true
  let W := grouped u v
  let V := interleave (u-1) (v-1)
  have hw : w.Perm W := by
    apply List.perm_iff_count.2
    intro a
    cases a <;> simp [W,u,v,grouped,List.count_append,List.count_replicate]
  have hh : w.Perm V := by
    apply List.perm_iff_count.2
    intro a
    cases a <;> simp [V,interleave,grouped,List.count_append,List.count_replicate,
      Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v),u,v] <;> omega
  have SW := shortest_perm _ h hw
  have SV := shortest_perm _ h hh
  let H := visited (stepPair s t) W
  let K := visited (stepPair s t) V
  have eH : (markers s t H).card=1 := by
    change (markers s t (visited (stepPair s t) (grouped u v))).card=1
    rw [grouped_unique_marker s t hne u v (by omega) (by omega) SW,Finset.card_singleton]
  have eK : (markers s t K).card=2 :=
    interleave_two_markers s t hne (u-1) (v-1) (by omega) (by omega) SV
  have hL := orbit_mul_markers_ge s t H
    (Finset.card_pos.1 (by rw [eH]; decide))
  have hK := orbit_mul_markers_ge s t K
    (Finset.card_pos.1 (by rw [eK]; decide))
  rw [eH,Nat.mul_one] at hL
  rw [eK] at hK
  have dis := marked_orbits_disjoint s t H K (by rw [eH,eK]; decide)
  have c := count_from_two_translation_orbits s t H K (visited_valid s t hne _ SW)
    (visited_valid s t hne _ SV) (visited_nonempty _ _ SW)
    (visited_nonempty _ _ SV) dis
  omega

theorem two_mixed_top_range {l : Nat} [NeZero l] (hl : 21 ≤ l)
    (s t : ZMod l) (hne : s≠t) (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 2 ≤ w.count false) (hv : 2 ≤ w.count true) :
    l+12 ≤ Nat.card (CircularCuts s t) := by
  have N := two_mixed_orbit_count s t hne w h hu hv
  omega

end ReversalFormal.ShortestCircular
