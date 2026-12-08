import ReversalFormal.SharpOverlapExistence
import ReversalFormal.AnchoredSelectorMass

namespace SharpBinaryInterval
open SharpOverlapExistence AnchoredSelectorMass ForcedSelectorPrefix
open SharpGapReduction DenseGapReduction
open SelectorCollisionRepair SharedSpectrumEndToEnd BifixGapRepair
open TaggedBifixComposition (Bits rev)
open scoped BigOperators

/-- A deterministic reserve of low selectors replaces the order-statistic
expectation. The remaining overlap selection needs only the uniform
matching moment, proved directly by finite counting. -/
theorem unconditional_sharp_support : sharpSupportExists minWidth := by
  intro w hw
  obtain ⟨S,scope,card,ov⟩ := uniform_low_overlap w hw.2
  let b := w/100000
  let N := ambient w
  have wn : w≤N := by dsimp [N,ambient]; omega
  have bw : b≤w := Nat.div_le_self _ _
  obtain ⟨T,ts,tc,tp,ov'⟩ := force_prefix S N w b scope card wn bw
  have bs : 1000000000000≤b := by
    have H := hw.2
    dsimp [minWidth,b] at *
    omega
  have scale : 3*N+1≤2^b := by
    have h : w<100000*(b+1) := by dsimp [b]; omega
    have u : 3*N+1≤1000000*b := by dsimp [N,ambient] at *; omega
    exact u.trans ((Nat.mul_le_mul_right b (show 1000000≤b by omega)).trans (pow_sq b (by omega)))
  let X := sortedDesc T tc
  let K := (43*w)/100
  have set_eq : Finset.univ.image X=T := sortedDesc_image T tc
  have top : 3*X ⟨0,by have := hw.1; omega⟩≤7*w := by
    have h := ts (Finset.orderEmbOfFin_mem T tc (⟨0,by have := hw.1; omega⟩ : Fin w).rev)
    have P := Finset.mem_range.mp h
    change 3*T.orderEmbOfFin tc (⟨0,by have := hw.1; omega⟩ : Fin w).rev≤7*w
    dsimp [N,ambient] at P
    omega
  have mass := anchor_mass tc bw tp ts scale
  refine ⟨X,K,sortedDesc_anti T tc,top,by exact mass.trans (Nat.mul_le_mul_right _ (by decide)),?_,?_⟩
  · dsimp [K]; omega
  · intro d hd
    rw [set_eq]
    have A := ov d hd
    have B := ov' d
    dsimp [b,K] at *
    omega

/-- End-to-end witness theorem: every integer in the explicit binary
bifix-free reversal band has an actual DFA pair, with both sizes minimal.
No selector-existence, reachability, or distinctness premise remains. -/
theorem unconditional_binary_interval (w₀ n r : ℕ) (hw₀ : minWidth≤w₀)
    (nLarge : 8*cutoff w₀+68≤n)
    (hr : 34*level n+8*cutoff w₀≤r)
    (endPoint : r+2≤2^((n-8*cutoff w₀)/34)) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  refine explicit_interval_of_sharp_support w₀ (le_trans (by decide : startWidth≤minWidth) hw₀)
    ?_ n r nLarge hr endPoint
  intro w hw
  exact unconditional_sharp_support w ⟨hw.1,hw₀.trans hw.2⟩


/-- Hide the deliberately loose finite cutoff behind a single absolute
constant. The conditions involve only the requested state sizes. -/
theorem absolute_interval :
    ∃ B : ℕ, ∀ n r : ℕ,
      B+68≤n → 34*(n+2).log2+B≤r → r+2≤2^((n-B)/34) →
      ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  have threshold : ∃ w₀, minWidth≤w₀ := ⟨minWidth,le_rfl⟩
  obtain ⟨w₀,hw₀⟩ := threshold
  exact ⟨8*cutoff w₀,fun n r h l u => unconditional_binary_interval w₀ n r hw₀ h l u⟩

/-- A formulation at exact gap, with the same absolute logarithmic
budget on the smaller side. -/
theorem absolute_gap :
    ∃ B : ℕ, ∀ D : ℕ, 0<D →
      ∃ s≤34*(D+2).log2+B, ∃ K : Bits,
        Valid K ∧ isMinimum K s ∧ isMinimum (rev K) (s+D) := by
  have threshold : ∃ w₀, minWidth≤w₀ := ⟨minWidth,le_rfl⟩
  obtain ⟨w₀,hw₀⟩ := threshold
  let B := 8*cutoff w₀
  refine ⟨B,?_⟩
  intro D hp
  let s := 34*level D+B
  have cpos : 0<cutoff w₀ := by unfold cutoff; positivity
  have m : 2≤min s (s+D) := by
    rw [min_eq_left (Nat.le_add_right _ _)]
    dsimp [s,B]; omega
  have b : s≠s+D → 34*level (max s (s+D)-min s (s+D))+8*cutoff w₀≤min s (s+D) := by
    intro _
    rw [max_eq_right (Nat.le_add_right _ _),min_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  refine ⟨s,le_rfl,?_⟩
  apply sharp_support_yields_spectrum w₀ (le_trans (by decide : startWidth≤minWidth) hw₀) _ s (s+D) m b
  intro w hw
  exact unconditional_sharp_support w ⟨hw.1,hw₀.trans hw.2⟩

end SharpBinaryInterval
#print axioms SharpBinaryInterval.absolute_gap
#print axioms SharpBinaryInterval.absolute_interval
