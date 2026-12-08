import Mathlib

namespace BlockReverseCharges

inductive Halves : List ℕ → Prop
  | nil : Halves []
  | singleton (x : ℕ) : Halves [x]
  | more {x y : ℕ} {xs : List ℕ} (h : 2*y ≤ x) :
      Halves (y::xs) → Halves (x::y::xs)

theorem half_chain_sum {xs : List ℕ} (h : Halves xs) :
    xs.sum ≤ 2*xs.headD 0 := by
  induction h with
  | nil => simp
  | singleton x => simp <;> omega
  | more h _ ih =>
    simp only [List.sum_cons, List.headD_cons] at ih ⊢
    omega

theorem repeat_digit_drop (t u g h before after later : ℕ)
    (hBefore : before < 2*g+t) (hAfter : before = 2*g+after)
    (hLater : later ≤ after) (hDigit : 2*h ≤ later) (hGain : u < h) :
    2*u < t := by omega

private theorem later_growth (r : ℕ → ℕ) (growth : ∀ j, r (j+1) ≤ 2*r j)
    (i t : ℕ) : r (i+t) ≤ 2^t*r i := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      r (i+(t+1)) ≤ 2*r (i+t) := growth (i+t)
      _ ≤ 2*(2^t*r i) := Nat.mul_le_mul_left 2 ih
      _ = 2^(t+1)*r i := by rw [pow_succ]; ac_rfl

theorem charge_for_ramp (r q : ℕ → ℕ)
    (growth : ∀ j, r (j+1) ≤ 2*r j)
    (subset_bound : ∀ j, r j ≤ 2^q j)
    {i j h t : ℕ} (hj : j=i+t) (ht : t≤h)
    (hjh : 2^h ≤ r j) :
    h-t ≤ q i := by
  have a := later_growth r growth i t
  rw [← hj] at a
  have b : 2^h ≤ 2^(t+q i) := by
    rw [pow_add]
    exact hjh.trans (a.trans (Nat.mul_le_mul_left (2^t) (subset_bound i)))
  have c : h≤t+q i := by
    by_contra! c
    exact (not_lt_of_ge b) (Nat.pow_lt_pow_right (by decide) c)
  omega

open scoped BigOperators

/-- Sum the disjoint costs of all tall layers and a prior ramp. It
does not multiply the maximum width by the number of all layers. -/
theorem count_tall_layers (q : ℕ → ℕ) (T F : Finset ℕ) (j h : ℕ)
    (hpos : 0<h) (hstarts : h≤j) (hF : F ⊆ T)
    (hTall : ∀ i ∈ F, j ≤ i ∧ h≤q i)
    (hRamp : ∀ i < h-1, j-h+1+i ∈ T ∧ i+1≤q (j-h+1+i)) :
    (∑ i ∈ Finset.range (h-1), (i+1)) + h*F.card ≤ ∑ i ∈ T, q i := by
  let e : ℕ ↪ ℕ := ⟨fun i => j-h+1+i, fun a b eq => Nat.add_left_cancel eq⟩
  let P := (Finset.range (h-1)).map e
  have hPT : P ⊆ T := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    exact (hRamp i (Finset.mem_range.mp hi)).1
  have d : Disjoint P F := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hf
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp ha
    have hle := (hTall a hf).1
    have hil := Finset.mem_range.mp hi
    change j-h+1+i=a at eq
    omega
  have h₁ : (∑ i ∈ Finset.range (h-1), (i+1)) ≤ ∑ a ∈ P, q a := by
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun i hi => (hRamp i (Finset.mem_range.mp hi)).2
  have h₂ : h*F.card ≤ ∑ a ∈ F, q a := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=F)
      (f:=fun _ => h) (g:=q) (fun a ha => (hTall a ha).2))
  calc
    _ ≤ (∑ a ∈ P, q a)+(∑ a ∈ F, q a) := Nat.add_le_add h₁ h₂
    _ = ∑ a ∈ P∪F, q a := (Finset.sum_union d).symm
    _ ≤ ∑ a ∈ T, q a := Finset.sum_le_sum_of_subset (Finset.union_subset hPT hF)

/-- Select the first tall layer and derive the whole ramp from the
ordinary binary branching and powerset width bounds. -/
theorem all_tall_layers_limit (r q : ℕ → ℕ) (ell h : ℕ)
    (hpos : 0<h) (seed : r 0≤1)
    (growth : ∀ j, r (j+1) ≤ 2*r j)
    (subset_bound : ∀ j, r j ≤ 2^q j) :
    let T := Finset.range (ell+1)
    let F := T.filter (fun i => 2^h ≤ r i)
    F.Nonempty →
      (∑ i ∈ Finset.range (h-1), (i+1)) + h*F.card ≤ ∑ i ∈ T, q i := by
  dsimp only
  let T := Finset.range (ell+1)
  let F := T.filter (fun i => 2^h ≤ r i)
  change F.Nonempty → _
  intro hF
  let j := F.min' hF
  have jmem : j ∈ F := F.min'_mem hF
  obtain ⟨jT,jTall⟩ := Finset.mem_filter.mp jmem
  have jstart : h≤j := by
    have jr : r j ≤ 2^j := by
      have z := later_growth r growth 0 j
      exact (by simpa using z.trans (Nat.mul_le_mul_left (2^j) seed))
    by_contra! a
    exact (not_lt_of_ge (jTall.trans jr)) (Nat.pow_lt_pow_right (by decide) a)
  apply count_tall_layers q T F j h hpos jstart
  · exact Finset.filter_subset _ _
  · intro a ha
    have jmin : j≤a := F.min'_le a ha
    have tall := (Finset.mem_filter.mp ha).2
    have qa : h≤q a := by
      by_contra! z
      exact (not_lt_of_ge (tall.trans (subset_bound a))) (Nat.pow_lt_pow_right (by decide) z)
    exact ⟨jmin,qa⟩
  · intro a ha
    have hjv : j<ell+1 := Finset.mem_range.mp jT
    have arc : j-h+1+a <ell+1 := by omega
    have hv := charge_for_ramp r q growth subset_bound
      (i:=j-h+1+a) (t:=h-1-a) (j:=j) (h:=h) (by omega) (by omega) jTall
    exact ⟨Finset.mem_range.mpr arc, by omega⟩

end BlockReverseCharges

#print axioms BlockReverseCharges.half_chain_sum
#print axioms BlockReverseCharges.repeat_digit_drop
#print axioms BlockReverseCharges.charge_for_ramp
#print axioms BlockReverseCharges.count_tall_layers

#print axioms BlockReverseCharges.all_tall_layers_limit
