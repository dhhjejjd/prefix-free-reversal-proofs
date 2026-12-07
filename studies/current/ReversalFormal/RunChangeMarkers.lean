import ReversalFormal.ShortestCircularReturns

namespace ReversalFormal.ShortestCircular
open scoped Pointwise
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

def markers {l : Nat} (s t : ZMod l) (H : Finset (ZMod l)) : Finset (ZMod l) :=
  H.filter (fun z => z+s∈H ∧ (z+s)+t∈H)

theorem markers_translate {l : Nat} (s t a : ZMod l) (H : Finset (ZMod l)) :
    markers s t (a +ᵥ H) = a +ᵥ markers s t H := by
  classical
  ext z
  have eq : a+(z-a)=z := by rw [add_comm]; exact sub_add_cancel z a
  have mem (u : ZMod l) : a+u ∈ a +ᵥ H ↔ u∈H := Finset.add_mem_vadd_finset_iff a
  set u := z-a
  rw [←eq]
  rw [Finset.add_mem_vadd_finset_iff]
  simp only [markers,Finset.mem_filter,add_assoc,mem]

/-- Translation symmetry can move a selected transition marker only
among other transition markers. -/
theorem stabilizer_le_marker_count {l : Nat} [NeZero l]
    (s t : ZMod l) (H : Finset (ZMod l)) (z : ZMod l)
    (hz : z∈markers s t H) :
    Nat.card (AddAction.stabilizer (ZMod l) H) ≤ (markers s t H).card := by
  classical
  let A := AddAction.stabilizer (ZMod l) H
  let f (a : A) : ↥(markers s t H) := ⟨a.val+z, by
    have eq : a.val +ᵥ H=H := AddAction.mem_stabilizer_iff.1 a.prop
    have em := (Finset.add_mem_vadd_finset_iff a.val).2 hz
    rwa [←markers_translate,eq] at em⟩
  have fi : Function.Injective f := by
    intro a b e
    exact Subtype.ext (add_right_cancel (congrArg (fun x : ↥(markers s t H) => x.val) e))
  have hc := Nat.card_le_card_of_injective f fi
  rw [Nat.card_eq_fintype_card (α:=↥(markers s t H)),Fintype.card_coe] at hc
  exact hc

theorem orbit_mul_markers_ge {l : Nat} [NeZero l]
    (s t : ZMod l) (H : Finset (ZMod l)) (hz : (markers s t H).Nonempty) :
    l ≤ translationCount H * (markers s t H).card := by
  classical
  letI : Fintype (AddAction.stabilizer (ZMod l) H) := Fintype.ofFinite _
  letI : Fintype (AddAction.orbit (ZMod l) H) := Fintype.ofFinite _
  have C := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup H (G:=ZMod l)
  have eq : translationCount H * Nat.card (AddAction.stabilizer (ZMod l) H) = l := by
    simpa [translationCount,Nat.card_eq_fintype_card,ZMod.card] using C
  obtain ⟨z,hz⟩ := hz
  calc
    l = translationCount H * Nat.card (AddAction.stabilizer (ZMod l) H) := eq.symm
    _ ≤ _ := Nat.mul_le_mul_left _ (stabilizer_le_marker_count s t H z hz)

theorem marked_orbits_disjoint {l : Nat}
    (s t : ZMod l) (H K : Finset (ZMod l))
    (hne : (markers s t H).card ≠ (markers s t K).card) :
    Disjoint (AddAction.orbit (ZMod l) H) (AddAction.orbit (ZMod l) K) := by
  apply Set.disjoint_left.2
  intro X hx hy
  obtain ⟨a,ea⟩ := AddAction.mem_orbit_iff.1 hx
  obtain ⟨b,eb⟩ := AddAction.mem_orbit_iff.1 hy
  change a +ᵥ H=X at ea
  change b +ᵥ K=X at eb
  apply hne
  calc
    _ = (markers s t (a +ᵥ H)).card := by rw [markers_translate,Finset.card_vadd_finset]
    _ = (markers s t (b +ᵥ K)).card := by rw [ea,eb]
    _ = _ := by rw [markers_translate,Finset.card_vadd_finset]

abbrev stepPair {l : Nat} (s t : ZMod l) (b : Bool) := if b then t else s

theorem marker_false {l : Nat} (s t : ZMod l) (hne : s≠t)
    (w : List Bool) (h : Shortest (stepPair s t) w) (i : Fin w.length)
    (hm : pos (stepPair s t) w i.val ∈ markers s t (visited (stepPair s t) w)) :
    w[i.val]=false :=
  ((unique_step_at (stepPair s t) w h hne i false).1 (Finset.mem_filter.1 hm).2.1).symm

theorem marker_next_labels {l : Nat} (s t : ZMod l) (hne : s≠t)
    (w : List Bool) (h : Shortest (stepPair s t) w) (i j : Fin w.length)
    (hj : j.val=i.val+1) :
    pos (stepPair s t) w i.val ∈ markers s t (visited (stepPair s t) w) ↔
      w[i.val]=false ∧ w[j.val]=true := by
  have N : pos (stepPair s t) w j.val =
      pos (stepPair s t) w i.val + stepPair s t w[i.val] := by
    rw [hj,step_at]
  constructor
  · intro H
    have bf := marker_false s t hne w h i H
    have bv := (Finset.mem_filter.1 H).2.2
    rw [bf] at N
    change pos (stepPair s t) w j.val=pos (stepPair s t) w i.val+s at N
    rw [←N] at bv
    exact ⟨bf,((unique_step_at (stepPair s t) w h hne j true).1 bv).symm⟩
  · rintro ⟨bf,bt⟩
    rw [bf] at N
    change pos (stepPair s t) w j.val=pos (stepPair s t) w i.val+s at N
    exact Finset.mem_filter.2 ⟨(mem_visited _ _ _).2 ⟨i,rfl⟩,
      (unique_step_at (stepPair s t) w h hne i false).2 bf.symm,
      by rw [←N]; exact (unique_step_at (stepPair s t) w h hne j true).2 bt.symm⟩

def grouped (u v : Nat) : List Bool := List.replicate u false ++ List.replicate v true

@[simp] theorem grouped_len (u v : Nat) : (grouped u v).length=u+v := by simp [grouped]

theorem grouped_label (u v : Nat) (i : Fin (grouped u v).length) :
    (grouped u v)[i.val]=false ↔ i.val < u := by
  unfold grouped
  by_cases h : i.val < u
  · have hi : i.val < (List.replicate u false).length := by simpa using h
    rw [List.getElem_append_left hi]
    simp [h]
  · have hi : (List.replicate u false).length ≤ i.val := by simpa using Nat.le_of_not_gt h
    rw [List.getElem_append_right hi]
    simp [h]

theorem grouped_unique_marker {l : Nat} (s t : ZMod l) (hne : s≠t)
    (u v : Nat) (hu : 0<u) (hv : 0<v)
    (h : Shortest (stepPair s t) (grouped u v)) :
    markers s t (visited (stepPair s t) (grouped u v)) =
      {pos (stepPair s t) (grouped u v) (u-1)} := by
  classical
  let w := grouped u v
  have wlen : w.length=u+v := grouped_len u v
  have hlt : u-1 < w.length := by omega
  let i : Fin w.length := ⟨u-1,hlt⟩
  let j : Fin w.length := ⟨u,by omega⟩
  have ij : j.val=i.val+1 := by change u=u-1+1; omega
  have iff_i : w[i.val]=false := (grouped_label u v i).2 (by change u-1<u; omega)
  have iff_j : w[j.val]=true := by
    have H : w[j.val]≠false := fun H => (Nat.lt_irrefl u) ((grouped_label u v j).1 H)
    cases e : w[j.val] <;> simp_all
  have hi : pos (stepPair s t) w i.val ∈ markers s t (visited (stepPair s t) w) :=
    (marker_next_labels s t hne w h i j ij).2 ⟨iff_i,iff_j⟩
  ext z
  rw [Finset.mem_singleton]
  constructor
  · intro hZ
    obtain ⟨k,hk⟩ := (mem_visited _ _ _).1 (Finset.mem_filter.1 hZ).1
    have mk : pos (stepPair s t) w k.val ∈ markers s t (visited (stepPair s t) w) := hk ▸ hZ
    have kl : k.val < u := (grouped_label u v k).1 (marker_false s t hne w h k mk)
    let next : Fin w.length := ⟨k.val+1,by omega⟩
    have H := ((marker_next_labels s t hne w h k next rfl).1 mk).2
    have nlt : ¬ next.val < u := fun e => by
      rw [(grouped_label u v next).2 e] at H
      contradiction
    have ke : k.val = u-1 := by
      change ¬k.val+1<u at nlt
      omega
    rw [←hk,ke]
  · rintro rfl
    exact hi

theorem mixed_grouped_count {l : Nat} [NeZero l] (s t : ZMod l) (hne : s≠t)
    (u v : Nat) (hu : 0<u) (hv : 0<v)
    (h : Shortest (stepPair s t) (grouped u v)) :
    l+1 ≤ Nat.card (CircularCuts s t) := by
  let H := visited (stepPair s t) (grouped u v)
  have e := grouped_unique_marker s t hne u v hu hv h
  have z : (markers s t H).Nonempty := by
    change (markers s t (visited (stepPair s t) (grouped u v))).Nonempty
    rw [e]; simp
  have hL := orbit_mul_markers_ge s t H z
  change l ≤ translationCount H * (markers s t (visited (stepPair s t) (grouped u v))).card at hL
  rw [e,Finset.card_singleton,Nat.mul_one] at hL
  have B := count_from_translation_orbit s t H (visited_valid s t hne _ h)
    (visited_nonempty _ _ h)
  omega

theorem mixed_shortest_count {l : Nat} [NeZero l] (s t : ZMod l) (hne : s≠t)
    (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 0 < w.count false) (hv : 0 < w.count true) :
    l+1 ≤ Nat.card (CircularCuts s t) := by
  have E : w.Perm (grouped (w.count false) (w.count true)) := by
    apply List.perm_iff_count.2
    intro a
    cases a <;> simp [grouped,List.count_append,List.count_replicate]
  exact mixed_grouped_count s t hne _ _ hu hv (shortest_perm _ h E)

end ReversalFormal.ShortestCircular
