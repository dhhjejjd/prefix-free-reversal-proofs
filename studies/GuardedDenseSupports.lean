import ReversalFormal.GuardedOverlapExistence
import ReversalFormal.AnchoredSelectorMass

namespace GuardedDenseSupports
open GuardedOverlapExistence AnchoredSelectorMass ForcedSelectorPrefix
open SelectorCollisionRepair DenseGapReduction
open scoped BigOperators

def Supports (w₀ : ℕ) : Prop :=
  ∀ (w : ℕ) (hw : 1≤w ∧ w₀≤w), ∃ (x : Fin w→ℕ) (K : ℕ), StrictAnti x ∧
    6*x ⟨0,by have := hw.1; omega⟩≤15*w ∧
    (∑ i : Fin w, (3*x i+1)*2^i.val)≤56*2^w ∧ 10000*K≤4009*w ∧
    ∀ d>0,(overlap (Finset.univ.image x) d).card≤K

theorem exists_supports : Supports minWidth := by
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
  let K := (4009*w)/10000
  have set_eq : Finset.univ.image X=T := sortedDesc_image T tc
  have top : 6*X ⟨0,by have := hw.1; omega⟩≤15*w := by
    have h := ts (Finset.orderEmbOfFin_mem T tc (⟨0,by have := hw.1; omega⟩ : Fin w).rev)
    have P := Finset.mem_range.mp h
    change 6*T.orderEmbOfFin tc (⟨0,by have := hw.1; omega⟩ : Fin w).rev≤15*w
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

end GuardedDenseSupports
#print axioms GuardedDenseSupports.exists_supports
