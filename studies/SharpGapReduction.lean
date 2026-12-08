import ReversalFormal.DenseGapReduction
import ReversalFormal.SharpSelectorApproximation

namespace SharpGapReduction
open SelectorIdealArithmetic SelectorPerturbation SelectorCollisionRepair
open SharedReverseCardinality BifixCommonPadding BifixGapRepair
open SharedSpectrumEndToEnd SharpSelectorApproximation DenseGapReduction
open TaggedBifixComposition (Bits rev)

theorem absorb_quadratic (w L : ℕ) (bw : startWidth≤w) (hL : L≤7*w+1024) :
    2*L*(L+1)+5≤2^(2*(w/10000)) := by
  let a := w/10000
  have ah : 10000000≤a := by dsimp [a,startWidth] at *; omega
  have wh : w<10000*(a+1) := by dsimp [a]; omega
  have h : 2*(L+2)≤150000*a := by omega
  have h' := h.trans (Nat.mul_le_mul_right a (show 150000≤a by omega))
  have k : 2*L*(L+1)+5≤ (2*(L+2))*(2*(L+2)) := by nlinarith
  have S := pow_sq a (show 4≤a by omega)
  change _ ≤ 2^(2*a)
  rw [Nat.mul_comm 2 a,pow_mul,pow_two]
  exact k.trans (Nat.mul_le_mul h' h' |>.trans (Nat.mul_le_mul S S))

theorem sharp_error_budget (w L K E D : ℕ) (bw : startWidth≤w) (hL : L≤7*w+1024)
    (frac : 100*K≤43*w) (hD : 2^w≤D)
    (error : E≤3+2*(L*((L+1)*2^K))) :
    E<D ∧ (2*L+5*w+8)+1+34*level E≤34*level D := by
  let a := 2*(w/10000)
  have hE : E+2≤(2*L*(L+1)+5)*2^K := by
    have pos : 0<(2:ℕ)^K := by positivity
    have p : 5≤5*(2:ℕ)^K := Nat.le_mul_of_pos_right _ pos
    rw [add_mul,Nat.mul_assoc,Nat.mul_assoc]
    omega
  have err : E+2≤2^(a+K) := by
    rw [pow_add]
    exact hE.trans (Nat.mul_le_mul_right _ (absorb_quadratic w L bw hL))
  have aL : a+K≤w := by dsimp [a]; omega
  have eLT : E<D := by
    have he := err.trans ((Nat.pow_le_pow_right (by decide) aL).trans hD)
    omega
  have el : level E≤a+K := level_of_cap _ _ err
  have dl : w≤level D := (Nat.le_log2 (by omega : D+2≠0)).mpr (hD.trans (by omega))
  have bw' : 100000000000≤w := bw
  constructor
  · exact eLT
  · dsimp [a] at el
    omega

def sharpSupportExists (w0 : ℕ) : Prop :=
    ∀ (w : ℕ) (hw : 1≤w ∧ w0≤w), ∃ (x : Fin w→ℕ) (K : ℕ), StrictAnti x ∧
      3*x ⟨0,by have := hw.1; omega⟩ ≤7*w ∧
      (∑ i : Fin w, (3*x i+1)*2^i.val)≤56*2^w ∧ 100*K≤43*w ∧
      ∀ d>0,(overlap (Finset.univ.image x) d).card≤K

/-- All numerical and language-level implications from the dense-support
existence statement to the exact spectrum criterion. -/
theorem sharp_support_yields_spectrum (w0 : ℕ) (hw0 : startWidth≤w0)
    (supports : sharpSupportExists w0) (n m : ℕ)
    (h : 2≤min n m)
    (bound : n≠m → 34*level (max n m-min n m)+8*cutoff w0≤min n m) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) m := by
  apply spectrum_from_selectors 34 (cutoff w0) level _ n m h bound
  intro D dp dc
  have Dl : w0+9≤D.log2 := (Nat.le_log2 dp.ne').mpr dc
  let W := D.log2-10
  have big0 : w0≤W+1 := by dsimp [W]; omega
  have big := hw0.trans big0
  have wp : 1≤W := by
    have hp : 2≤startWidth := by decide
    omega
  have low : 512*2^(W+1)≤D := by
    rw [show (512:ℕ)=2^9 by decide,←pow_add,show 9+(W+1)=D.log2 by dsimp [W]; omega]
    exact (Nat.le_log2 dp.ne').mp le_rfl
  have high : D<512*2^(W+2) := by
    rw [show (512:ℕ)=2^9 by decide,←pow_add,show 9+(W+2)=D.log2+1 by dsimp [W]; omega]
    exact (Nat.log2_lt dp.ne').mp (by omega)
  obtain ⟨x,K,ord,hx,mass,fr,ov⟩ := supports (W+1) ⟨by omega,big0⟩
  have bas : ideal (triple x) ≤ D := by
    rw [pow_succ] at mass low
    have m : (weight (triple x):ℤ)≤56*2^W*2 := by exact_mod_cast (by simpa [Nat.mul_assoc,weight,triple] using mass : weight (triple x)≤56*2^W*2)
    have l : 512*2^W*2≤(D:ℤ) := by exact_mod_cast (by simpa [Nat.mul_assoc] using low : 512*2^W*2≤D)
    have pos : (0:ℤ)<2^W := by positivity
    have co : (0:ℤ)≤cost (triple x) := Int.natCast_nonneg _
    unfold ideal
    push_cast
    omega
  obtain ⟨L,E,T,card,last,l,e,eq⟩ := approximate_by_overlap wp x ord _ K D hx bas high ov
  have lo : 2^(W+1)≤D := le_trans (by omega) low
  obtain ⟨lt,eb⟩ := sharp_error_budget (W+1) L K E D big l fr lo e
  refine ⟨L,W,E,T,card,last,lt,?_,?_⟩
  · omega
  · by_cases z : E=0
    · exact Or.inl ⟨z,by omega⟩
    · exact Or.inr ⟨Nat.pos_of_ne_zero z,eb⟩


theorem explicit_interval_of_sharp_support (w0 : ℕ) (hw0 : startWidth≤w0)
    (supports : sharpSupportExists w0) (n r : ℕ)
    (nLarge : 8*cutoff w0+68≤n)
    (hr : 34*level n+8*cutoff w0≤r)
    (endPoint : r+2≤2^((n-8*cutoff w0)/34)) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  have cpos : 0<cutoff w0 := by unfold cutoff; positivity
  apply sharp_support_yields_spectrum w0 hw0 supports n r (le_min (by omega) (by omega))
  intro ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [max_eq_right lt.le,min_eq_left lt.le]
    have D : (r-n)+2 ≤ 2^((n-8*cutoff w0)/34) := by omega
    have k := level_of_cap (r-n) _ D
    omega
  · rw [max_eq_left lt.le,min_eq_right lt.le]
    have H := level_mono (show n-r≤n by omega)
    omega

end SharpGapReduction
#print axioms SharpGapReduction.sharp_support_yields_spectrum
#print axioms SharpGapReduction.explicit_interval_of_sharp_support
