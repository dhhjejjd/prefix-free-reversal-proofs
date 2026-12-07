import ReversalFormal.CircularCutCounting

namespace ReversalFormal.ShortestCircular
variable {G : Type u} [AddCommGroup G]

def weight (step : Bool → G) (w : List Bool) : G := (w.map step).sum

@[simp] theorem weight_append (step : Bool → G) (v w : List Bool) :
    weight step (v++w)=weight step v+weight step w := by
  simp [weight,List.map_append,List.sum_append]

@[simp] theorem weight_single (step : Bool → G) (b : Bool) :
    weight step [b]=step b := by simp [weight]

def pos (step : Bool → G) (w : List Bool) (i : Nat) : G :=
  weight step (w.take i)

structure Shortest (step : Bool → G) (w : List Bool) : Prop where
  positive : w ≠ []
  returns : weight step w = 0
  minimal : ∀ v : List Bool, v ≠ [] → weight step v = 0 → w.length ≤ v.length

theorem shortest_exists (step : Bool → G)
    (hex : ∃ w, w ≠ [] ∧ weight step w = 0) : ∃ w, Shortest step w := by
  classical
  let P (n : Nat) := ∃ w, w ≠ [] ∧ weight step w = 0 ∧ w.length=n
  have E : ∃ n, P n := by obtain ⟨w,hn,hz⟩ := hex; exact ⟨w.length,w,hn,hz,rfl⟩
  obtain ⟨w,hn,hz,he⟩ := Nat.find_spec E
  refine ⟨w,hn,hz,fun v hv hr => ?_⟩
  rw [he]
  exact Nat.find_min' E ⟨v,hv,hr,rfl⟩

theorem shortest_zmod_exists {l : Nat} (hl : 0 < l) (step : Bool → ZMod l) :
    ∃ w, Shortest step w := by
  apply shortest_exists
  refine ⟨List.replicate l false,List.ne_nil_of_length_pos (by simpa),?_⟩
  simp [weight,nsmul_eq_mul]

theorem shortest_perm (step : Bool → G) {w v : List Bool}
    (h : Shortest step w) (hp : List.Perm w v) : Shortest step v := by
  refine ⟨by intro hnil; rw [hnil] at hp; exact h.positive hp.eq_nil,?_,?_⟩
  · exact ((hp.map step).sum_eq).symm.trans h.returns
  · intro u hu e
    rw [←hp.length_eq]
    exact h.minimal u hu e

private def seg (w : List Bool) (i j : Nat) : List Bool := (w.take j).drop i
private def rest (w : List Bool) (i j : Nat) : List Bool := w.take i ++ w.drop j

private theorem take_split (w : List Bool) {i j : Nat} (h : i ≤ j) :
    w.take i ++ seg w i j = w.take j := by
  have E := List.take_append_drop i (w.take j)
  rwa [List.take_take,min_eq_left h] at E

private theorem seg_len (w : List Bool) {i j : Nat} (hj : j≤w.length) :
    (seg w i j).length = j-i := by
  simp [seg,List.length_take_of_le hj]

private theorem rest_len (w : List Bool) {i j : Nat} (hi : i≤w.length) :
    (rest w i j).length = i+(w.length-j) := by
  simp [rest,List.length_take_of_le hi]

private theorem pos_add_seg (step : Bool → G) (w : List Bool) {i j : Nat} (h : i ≤ j) :
    pos step w j = pos step w i + weight step (seg w i j) := by
  unfold pos
  rw [←take_split w h,weight_append]

private theorem rest_seg_weight (step : Bool → G) (w : List Bool) {i j : Nat} (h : i ≤ j) :
    weight step (rest w i j) + weight step (seg w i j) = weight step w := by
  calc
    _ = weight step (w.take i ++ seg w i j) + weight step (w.drop j) := by
      simp only [rest,weight_append]
      ac_rfl
    _ = weight step w := by rw [take_split w h,←weight_append,List.take_append_drop]

/-- A shortest positive return does not visit any position twice before
its last step. -/
theorem pos_injective (step : Bool → G) (w : List Bool) (h : Shortest step w) :
    Function.Injective (fun i : Fin w.length => pos step w i.val) := by
  have no (i j : Fin w.length) (lt : i.val < j.val) (e : pos step w i.val=pos step w j.val) :
      False := by
    have nl : 0 < (seg w i.val j.val).length := by
      rw [seg_len w j.isLt.le]
      omega
    have sum : weight step (seg w i.val j.val)=0 := by
      apply add_left_cancel (a:=pos step w i.val)
      rw [add_zero,←pos_add_seg step w lt.le,e]
    have bad := h.minimal _ (List.ne_nil_of_length_pos nl) sum
    rw [seg_len w j.isLt.le] at bad
    have hj := j.isLt
    omega
  intro i j eq
  have cmp : i.val < j.val ∨ i.val = j.val ∨ j.val < i.val := by omega
  rcases cmp with lt|e|gt
  · exact (no i j lt eq).elim
  · exact Fin.ext e
  · exact (no j i gt eq.symm).elim

/-- Any allowed edge between visited vertices is the actual next edge.
In the forward case an extra edge closes the complementary segment;
in the backward case it closes the segment between the two vertices. -/
theorem arc_next (step : Bool → G) (w : List Bool) (h : Shortest step w)
    (i j : Fin w.length) (b : Bool)
    (e : pos step w i.val + step b = pos step w j.val) :
    j.val=i.val+1 ∨ (i.val+1=w.length ∧ j.val=0) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases lt : i.val < j.val
  · have eq : weight step (seg w i.val j.val)=step b := by
      apply add_left_cancel (a:=pos step w i.val)
      rw [←pos_add_seg step w lt.le, e]
    have sum : weight step (rest w i.val j.val ++ [b])=0 := by
      rw [weight_append,weight_single,←eq,rest_seg_weight step w lt.le,h.returns]
    have bad := h.minimal _ (by simp) sum
    rw [List.length_append,rest_len w hi.le] at bad
    simp only [List.length_singleton] at bad
    exact Or.inl (by omega)
  · have ge : j.val ≤ i.val := by omega
    have sum : weight step (seg w j.val i.val ++ [b])=0 := by
      rw [weight_append,weight_single]
      apply add_left_cancel (a:=pos step w j.val)
      rw [add_zero,←add_assoc,←pos_add_seg step w ge,e]
    have bad := h.minimal _ (by simp) sum
    rw [List.length_append,seg_len w hi.le] at bad
    simp only [List.length_singleton] at bad
    exact Or.inr ⟨by omega,by omega⟩

noncomputable def visited (step : Bool → G) (w : List Bool) : Finset G := by
  classical
  exact Finset.univ.image (fun i : Fin w.length => pos step w i.val)

theorem mem_visited (step : Bool → G) (w : List Bool) (z : G) :
    z ∈ visited step w ↔ ∃ i : Fin w.length, pos step w i.val = z := by
  classical simp [visited]

theorem visited_card (step : Bool → G) (w : List Bool) (h : Shortest step w) :
    (visited step w).card = w.length := by
  classical
  unfold visited
  rw [Finset.card_image_of_injective _ (pos_injective step w h)]
  simp

theorem visited_nonempty (step : Bool → G) (w : List Bool) (h : Shortest step w) :
    (visited step w).Nonempty := by
  rw [←Finset.card_pos,visited_card step w h,List.length_pos_iff]
  exact h.positive

theorem step_at (step : Bool → G) (w : List Bool) (i : Fin w.length) :
    pos step w (i.val+1)=pos step w i.val+step w[i.val] := by
  unfold pos
  rw [List.take_succ_eq_append_getElem i.isLt,weight_append,weight_single]

theorem next_visited (step : Bool → G) (w : List Bool) (h : Shortest step w)
    (i : Fin w.length) :
    pos step w i.val + step w[i.val] ∈ visited step w := by
  rw [←step_at step w i,mem_visited]
  by_cases hi : i.val+1 < w.length
  · exact ⟨⟨i.val+1,hi⟩,rfl⟩
  · have hi' : i.val+1=w.length := by have := i.isLt; omega
    refine ⟨⟨0,List.length_pos_iff.mpr h.positive⟩,?_⟩
    change pos step w 0=pos step w (i.val+1)
    rw [hi']
    simpa [pos,weight] using h.returns.symm

theorem unique_step_at (step : Bool → G) (w : List Bool) (h : Shortest step w)
    (hs : step false ≠ step true) (i : Fin w.length) (b : Bool) :
    pos step w i.val + step b ∈ visited step w ↔ b=w[i.val] := by
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := (mem_visited step w _).1 hm
    obtain ⟨k,hk⟩ := (mem_visited step w _).1 (next_visited step w h i)
    have uj := arc_next step w h i j b hj.symm
    have uk := arc_next step w h i k w[i.val] hk.symm
    have ej : j=k := by
      apply Fin.ext
      have jlt := j.isLt
      have klt := k.isLt
      omega
    subst k
    have e := add_left_cancel (hj.symm.trans hk)
    cases b <;> cases hw : w[i.val] <;> simp_all
  · rintro rfl
    exact next_visited step w h i

/-- The vertex set of a shortest return is an induced directed cycle in
the two-generator graph, hence is a valid circular cut. -/
theorem visited_valid {l : Nat} (s t : ZMod l) (hne : s ≠ t)
    (w : List Bool)
    (h : Shortest (fun b => if b then t else s) w) :
    ExitObstructions.CircularValid s t (visited (fun b => if b then t else s) w) := by
  let f (b : Bool) := if b then t else s
  intro u hu
  obtain ⟨i,rfl⟩ := (mem_visited f w _).1 hu
  have e0 := unique_step_at f w h hne i false
  have e1 := unique_step_at f w h hne i true
  change pos f w i.val + f false ∈ visited f w ↔
    pos f w i.val + f true ∉ visited f w
  rw [e0,e1]
  cases w[i.val] <;> simp

end ReversalFormal.ShortestCircular
