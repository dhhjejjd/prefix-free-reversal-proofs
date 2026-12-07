import ReversalFormal.TwoMixedOrbits

namespace ReversalFormal.ShortestCircular
open scoped Pointwise
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

def tripleMarkers {l : Nat} (s t : ZMod l) (H : Finset (ZMod l)) : Finset (ZMod l) :=
  (markers s t H).filter (fun z => ((z+s)+t)+t ∈ H)

theorem tripleMarkers_translate {l : Nat} (s t a : ZMod l) (H : Finset (ZMod l)) :
    tripleMarkers s t (a +ᵥ H) = a +ᵥ tripleMarkers s t H := by
  classical
  ext z
  have eq : a+(z-a)=z := by rw [add_comm]; exact sub_add_cancel z a
  have mem (T : Finset (ZMod l)) (u : ZMod l) : a+u ∈ a +ᵥ T ↔ u∈T :=
    Finset.add_mem_vadd_finset_iff a
  set u := z-a
  rw [←eq]
  rw [mem]
  simp only [tripleMarkers,Finset.mem_filter,markers_translate,add_assoc,mem]

private theorem orbit_full_of_unique_marker {l : Nat} [NeZero l]
    (J : Finset (ZMod l) → Finset (ZMod l))
    (hJ : ∀ (a : ZMod l) (H : Finset (ZMod l)), J (a +ᵥ H) = a +ᵥ J H)
    (H : Finset (ZMod l)) (z : ZMod l) (hz : J H={z}) :
    l ≤ translationCount H := by
  classical
  let A := AddAction.stabilizer (ZMod l) H
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype (AddAction.orbit (ZMod l) H) := Fintype.ofFinite _
  have T := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup H (G:=ZMod l)
  have eq : translationCount H * Nat.card A = l := by
    simpa [translationCount,Nat.card_eq_fintype_card,ZMod.card,A] using T
  have az (x : A) : x.val=0 := by
    have hx : x.val +ᵥ H=H := AddAction.mem_stabilizer_iff.1 x.prop
    have M := (Finset.add_mem_vadd_finset_iff x.val).2
      (show z ∈ J H by rw [hz]; exact Finset.mem_singleton_self z)
    rw [←hJ,hx,hz,Finset.mem_singleton] at M
    exact add_right_cancel (M.trans (zero_add z).symm)
  have inj : Function.Injective (fun _ : A => ()) :=
    fun x y _ => Subtype.ext ((az x).trans (az y).symm)
  have B := Nat.card_le_card_of_injective (fun _ : A => ()) inj
  have one : Nat.card A ≤ 1 := by simpa using B
  calc
    l = translationCount H * Nat.card A := eq.symm
    _ ≤ translationCount H * 1 := Nat.mul_le_mul_left _ one
    _ = _ := Nat.mul_one _

/-- A long second run has one, not two, occurrences of the pattern
first–second–second in the four-run word, which pins its translation. -/
theorem interleave_unique_triple {l : Nat} (s t : ZMod l) (hne : s≠t)
    (u v : Nat) (hu : 0<u) (hv : 2≤v)
    (h : Shortest (stepPair s t) (interleave u v)) :
    tripleMarkers s t (visited (stepPair s t) (interleave u v)) =
      {pos (stepPair s t) (interleave u v) (u-1)} := by
  classical
  let w := interleave u v
  have wl : w.length=u+v+2 := interleave_len u v
  let I : Fin w.length := ⟨u-1,by omega⟩
  let J : Fin w.length := ⟨u,by omega⟩
  let K : Fin w.length := ⟨u+1,by omega⟩
  let L : Fin w.length := ⟨u+v,by omega⟩
  let M : Fin w.length := ⟨u+v+1,by omega⟩
  let O : Fin w.length := ⟨0,by omega⟩
  let f := stepPair s t
  have ff (i : Fin w.length) (H : i.val < u ∨ i.val = u+v) : w[i.val]=false :=
    (interleave_label u v i).2 H
  have tt (i : Fin w.length) (H : ¬(i.val < u ∨ i.val = u+v)) : w[i.val]=true := by
    have hn : w[i.val]≠false := fun e => H ((interleave_label u v i).1 e)
    cases e : w[i.val] <;> simp_all
  have nextF (i j : Fin w.length) (eq : j.val=i.val+1) (b : w[i.val]=false) :
      pos f w j.val=pos f w i.val+s := by
    rw [eq,step_at f w i,b]; rfl
  have nextT (i j : Fin w.length) (eq : j.val=i.val+1) (b : w[i.val]=true) :
      pos f w j.val=pos f w i.val+t := by
    rw [eq,step_at f w i,b]; rfl
  have e1 := nextF I J (by change u=u-1+1; omega) (ff I (by change u-1<u ∨ _; omega))
  have e2 := nextT J K rfl (tt J (by change ¬(u<u ∨ u=u+v); omega))
  have e3 := nextF L M rfl (ff L (Or.inr rfl))
  have Mtrue := tt M (by change ¬(u+v+1<u ∨ u+v+1=u+v); omega)
  have last := step_at f w M
  rw [Mtrue] at last
  have el : M.val+1=w.length := by change u+v+1+1=w.length; omega
  have close : pos f w 0 = pos f w w.length := by
    simpa [pos,weight] using h.returns.symm
  have e4 : pos f w O.val=pos f w M.val+t := by
    rw [el] at last
    exact close.trans last
  have good : ((pos f w I.val+s)+t)+t ∈ visited f w := by
    rw [←e1,←e2]
    exact (unique_step_at f w h hne K true).2
      (tt K (by change ¬(u+1<u ∨ u+1=u+v); omega)).symm
  have bad : ((pos f w L.val+s)+t)+t ∉ visited f w := by
    rw [←e3,←e4]
    intro J
    have e := (unique_step_at f w h hne O true).1 J
    rw [ff O (Or.inl hu)] at e
    contradiction
  change tripleMarkers s t (visited f w) = {pos f w I.val}
  unfold tripleMarkers
  rw [interleave_marker_set s t hne u v hu (by omega) h]
  change ({pos f w I.val,pos f w L.val} : Finset (ZMod l)).filter
    (fun z => ((z+s)+t)+t ∈ visited f w) = {pos f w I.val}
  rw [Finset.filter_insert,if_pos good,Finset.filter_singleton]
  simp [bad]

theorem asymmetric_mixed_top_range {l : Nat} [NeZero l] (hl : 17 ≤ l)
    (s t : ZMod l) (hne : s≠t) (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 2 ≤ w.count false) (hv : 3 ≤ w.count true) :
    l+12 ≤ Nat.card (CircularCuts s t) := by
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
      Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v),u,v]
  have SW := shortest_perm _ h hw
  have SV := shortest_perm _ h hh
  let H := visited (stepPair s t) W
  let K := visited (stepPair s t) V
  have eh := grouped_unique_marker s t hne u v (by omega) (by omega) SW
  have ek := interleave_unique_triple s t hne (u-1) (v-1) (by omega) (by omega) SV
  have bh := orbit_full_of_unique_marker (markers s t) (markers_translate s t) H _ eh
  have bk := orbit_full_of_unique_marker (tripleMarkers s t) (tripleMarkers_translate s t) K _ ek
  have eH : (markers s t H).card=1 := by
    change (markers s t (visited (stepPair s t) (grouped u v))).card=1
    rw [eh,Finset.card_singleton]
  have eK : (markers s t K).card=2 :=
    interleave_two_markers s t hne (u-1) (v-1) (by omega) (by omega) SV
  have dis := marked_orbits_disjoint s t H K (by rw [eH,eK]; decide)
  have c := count_from_two_translation_orbits s t H K (visited_valid s t hne _ SW)
    (visited_valid s t hne _ SV) (visited_nonempty _ _ SW)
    (visited_nonempty _ _ SV) dis
  omega


def circularSwap {l : Nat} (s t : ZMod l) : CircularCuts s t ≃ CircularCuts t s where
  toFun H := ⟨H.val,fun u hu => by
    classical
    simpa only [not_not] using (not_congr (H.prop u hu)).symm⟩
  invFun H := ⟨H.val,fun u hu => by
    classical
    simpa only [not_not] using (not_congr (H.prop u hu)).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weight_swapped {l : Nat} (s t : ZMod l) (w : List Bool) :
    weight (stepPair t s) (w.map (!·)) = weight (stepPair s t) w := by
  unfold weight
  rw [List.map_map]
  have e : stepPair t s ∘ (!·) = stepPair s t := by
    funext b
    cases b <;> rfl
  rw [e]

theorem shortest_swapped {l : Nat} (s t : ZMod l) (w : List Bool)
    (h : Shortest (stepPair s t) w) : Shortest (stepPair t s) (w.map (!·)) := by
  refine ⟨?_,(weight_swapped s t w).trans h.returns,?_⟩
  · have hpos := List.length_pos_iff.2 h.positive
    exact List.ne_nil_of_length_pos (by simpa)
  · intro v hv hz
    have hpos := List.length_pos_iff.2 hv
    have n : v.map (!·) ≠ [] := List.ne_nil_of_length_pos (by simpa)
    have B := h.minimal (v.map (!·)) n ((weight_swapped t s v).trans hz)
    simpa using B

theorem count_swap_labels (w : List Bool) (b : Bool) :
    (w.map (!·)).count b = w.count (!b) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    cases z <;> cases b <;> simp_all [List.count_cons]

/-- Except for the balanced four-step case, any mixed shortest return
using both labels at least twice gives the sharp range already at 17. -/
theorem mixed_not_balanced_top_range {l : Nat} [NeZero l] (hl : 17 ≤ l)
    (s t : ZMod l) (hne : s≠t) (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 2 ≤ w.count false) (hv : 2 ≤ w.count true)
    (hb : 3 ≤ w.count false ∨ 3 ≤ w.count true) :
    l+12 ≤ Nat.card (CircularCuts s t) := by
  rcases hb with b|b
  · have H := asymmetric_mixed_top_range hl t s hne.symm (w.map (!·))
      (shortest_swapped s t w h)
      (by simpa [count_swap_labels] using hv)
      (by simpa [count_swap_labels] using b)
    rw [Nat.card_congr (circularSwap t s)] at H
    exact H
  · exact asymmetric_mixed_top_range hl s t hne w h hu b


/-- The genuinely balanced shortest word forces an element of order 2.
Thus, below 21 in the target range, only circumferences 18 and 20 remain. -/
theorem balanced_even {l : Nat} [NeZero l] (s t : ZMod l)
    (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : w.count false=2) (hv : w.count true=2) : 2 ∣ l := by
  have E : w.Perm (grouped 2 2) := by
    apply List.perm_iff_count.2
    intro a
    cases a <;> simp [grouped,List.count_append,List.count_replicate,hu,hv]
  have H := shortest_perm _ h E
  have W : (s+s)+(t+t)=0 := by simpa [grouped,weight,stepPair,add_assoc] using H.returns
  have Z : (2 : Nat) • (s+t) = 0 := by
    rw [two_nsmul]
    calc
      _ = (s+s)+(t+t) := by ac_rfl
      _ = 0 := W
  have N : s+t≠0 := by
    intro e
    have hshort : weight (stepPair s t) [false,true] = 0 := by
      simpa [weight,stepPair] using e
    have X := H.minimal [false,true] (by simp) hshort
    simp at X
  have dv := addOrderOf_dvd_of_nsmul_eq_zero Z
  rcases (Nat.dvd_prime Nat.prime_two).1 dv with e|e
  · exact (N (AddMonoid.addOrderOf_eq_one_iff.1 e)).elim
  · have B : addOrderOf (s+t) ∣ Fintype.card (ZMod l) := addOrderOf_dvd_card
    rwa [ZMod.card,e] at B

theorem mixed_top_only_two_exceptions {l : Nat} [NeZero l] (hl : 17 ≤ l)
    (s t : ZMod l) (hne : s≠t) (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 2 ≤ w.count false) (hv : 2 ≤ w.count true) :
    l+12 ≤ Nat.card (CircularCuts s t) ∨
      ((l=18 ∨ l=20) ∧ w.count false=2 ∧ w.count true=2) := by
  by_cases L : 21 ≤ l
  · exact Or.inl (two_mixed_top_range L s t hne w h hu hv)
  by_cases C : 3 ≤ w.count false ∨ 3 ≤ w.count true
  · exact Or.inl (mixed_not_balanced_top_range hl s t hne w h hu hv C)
  have uf : w.count false=2 := by omega
  have vf : w.count true=2 := by omega
  have E := balanced_even s t w h uf vf
  exact Or.inr ⟨by omega,uf,vf⟩

end ReversalFormal.ShortestCircular
