import ReversalFormal.SharedSelectorApproximation
import ReversalFormal.BifixCommonPadding

namespace DenseGapReduction
open SelectorIdealArithmetic SelectorPerturbation SelectorCollisionRepair
open SharedSelectorApproximation SharedReverseCardinality BifixCommonPadding BifixGapRepair
open SharedSpectrumEndToEnd
open TaggedBifixComposition (Bits rev)

def startWidth : ℕ := 100000000000
def cutoff (w0 : ℕ) : ℕ := 2^(w0+9)
def level (D : ℕ) : ℕ := (D+2).log2

theorem pow_sq (k : ℕ) (h : 4≤k) : k*k≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : 4≤k
    · have X : k*k+2*k+1≤2*(k*k) := by
        have nz := Nat.mul_le_mul_left k (show 3≤k by omega)
        nlinarith
      rw [pow_succ]
      calc
        (k+1)*(k+1) = k*k+2*k+1 := by ring
        _ ≤ 2*(k*k) := X
        _ ≤ 2^k*2 := by have t := ih e; omega
    · have e : k=3 := by omega
      subst k
      decide

theorem absorb_poly (w L : ℕ) (b : startWidth≤w) (hL : L≤21*w+1024) :
    2*(L+1)+5≤2^(w/10000) := by
  let k := w/10000
  have bh : 10000000≤k := by dsimp [k,startWidth] at *; omega
  have wh : w<10000*(k+1) := by dsimp [k]; omega
  have poly : 2*(L+1)+5≤10000000*k := by omega
  exact poly.trans ((Nat.mul_le_mul_right k bh).trans (pow_sq k (by omega)))

theorem error_budget (w L E D : ℕ) (bw : startWidth≤w) (hL : L≤21*w+1024)
    (hD : 2^w≤D)
    (error : (E-3)^1000≤(2*(L+1))^1000*2^(594*w)) :
    E<D ∧ (2*L+5*w+8)+1+116*level E≤116*level D := by
  let a := 594*w/1000+1
  let k := w/10000
  have ex : 594*w≤a*1000 := by dsimp [a]; omega
  have p : (E-3)^1000≤((2*(L+1))*2^a)^1000 := by
    rw [mul_pow,←pow_mul]
    exact error.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ex))
  have e3 : E-3≤(2*(L+1))*2^a := by
    by_contra! h
    exact (not_le_of_gt (Nat.pow_lt_pow_left h (by decide))) p
  have e : E+2≤(2*(L+1)+5)*2^a := by
    rw [add_mul]
    have X : 0<2^a := by positivity
    omega
  have err : E+2≤2^(k+a) := by
    rw [pow_add]
    exact e.trans (Nat.mul_le_mul_right _ (absorb_poly w L bw hL))
  have bw' : 100000000000≤w := bw
  have aL : k+a≤w := by dsimp [a,k]; omega
  have eLT : E<D := by
    have he := err.trans ((Nat.pow_le_pow_right (by decide) aL).trans hD)
    omega
  have el : level E≤k+a := by
    by_contra! H
    have HH := (Nat.le_log2 (by omega : E+2≠0)).mp H
    have LT : (2:ℕ)^(k+a)<2^(level E) := Nat.pow_lt_pow_right (by decide) H
    omega
  have dl : w≤level D := (Nat.le_log2 (by omega : D+2≠0)).mpr (hD.trans (by omega))
  constructor
  · exact eLT
  · dsimp [k,a] at el
    omega

def denseSupportExists (w0 : ℕ) : Prop :=
    ∀ (w : ℕ) (hw : 1≤w ∧ w0≤w), ∃ (x : Fin w→ℕ) (K : ℕ), StrictAnti x ∧
      x ⟨0,by have := hw.1; omega⟩ ≤7*w ∧
      (∑ i : Fin w, (3*x i+1)*2^i.val)≤168*2^w ∧ 1000*K≤143*w ∧
      ∀ d>0,(overlap (Finset.univ.image x) d).card≤K

/-- All numerical and language-level implications from the dense-support
existence statement to the exact spectrum criterion. -/
theorem dense_support_yields_spectrum (w0 : ℕ) (hw0 : startWidth≤w0)
    (supports : denseSupportExists w0) (n m : ℕ)
    (h : 2≤min n m)
    (bound : n≠m → 116*level (max n m-min n m)+8*cutoff w0≤min n m) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) m := by
  apply spectrum_from_selectors 116 (cutoff w0) level _ n m h bound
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
  obtain ⟨L,E,T,card,last,hL,e,eq⟩ := approximate_dense wp x ord K D hx mass low high fr ov
  have l : L≤21*(W+1)+1024 := by omega
  have lo : 2^(W+1)≤D := le_trans (by omega) low
  obtain ⟨lt,eb⟩ := error_budget (W+1) L E D big l lo e
  refine ⟨L,W,E,T,card,last,lt,?_,?_⟩
  · omega
  · by_cases z : E=0
    · exact Or.inl ⟨z,by omega⟩
    · exact Or.inr ⟨Nat.pos_of_ne_zero z,eb⟩


theorem level_mono {a b : ℕ} (le : a≤b) : level a≤level b := by
  have h := (Nat.le_log2 (by omega : a+2≠0)).mp (le_rfl (a:=level a))
  exact (Nat.le_log2 (by omega : b+2≠0)).mpr (h.trans (by omega))

theorem level_of_cap (D k : ℕ) (h : D+2≤2^k) : level D≤k := by
  by_contra! bad
  have p := (Nat.le_log2 (by omega : D+2≠0)).mp (le_rfl (a:=level D))
  have v : (2:ℕ)^k<2^(level D) := Nat.pow_lt_pow_right (by decide) bad
  omega

theorem explicit_interval_of_dense_support (w0 : ℕ) (hw0 : startWidth≤w0)
    (supports : denseSupportExists w0) (n r : ℕ)
    (nLarge : 8*cutoff w0+232≤n)
    (hr : 116*level n+8*cutoff w0≤r)
    (endPoint : r+2≤2^((n-8*cutoff w0)/116)) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  have cpos : 0<cutoff w0 := by unfold cutoff; positivity
  apply dense_support_yields_spectrum w0 hw0 supports n r (le_min (by omega) (by omega))
  intro ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [max_eq_right lt.le,min_eq_left lt.le]
    have D : (r-n)+2 ≤ 2^((n-8*cutoff w0)/116) := by omega
    have k := level_of_cap (r-n) _ D
    omega
  · rw [max_eq_left lt.le,min_eq_right lt.le]
    have H := level_mono (show n-r≤n by omega)
    omega

end DenseGapReduction
#print axioms DenseGapReduction.dense_support_yields_spectrum
#print axioms DenseGapReduction.explicit_interval_of_dense_support
