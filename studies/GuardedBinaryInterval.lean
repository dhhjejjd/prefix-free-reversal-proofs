import ReversalFormal.GuardedExactSpectrum

namespace GuardedBinaryInterval
open scoped BigOperators
open GuardedDenseSupports GuardedOverlapExistence BifixGapRepair BifixCommonPadding
open SharedSpectrumEndToEnd
open TaggedBifixComposition (Bits rev)
open DenseGapReduction (level level_mono level_of_cap pow_sq)

def costBudget (D : ℕ) := 96*level D/5
def cutoff (w₀ : ℕ) := 2^(w₀+7)

theorem cost_mono {a b : ℕ} (h : a≤b) : costBudget a≤costBudget b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (level_mono h))

theorem absorb (w L : ℕ) (hw : minWidth≤w) (hL : 2*L≤15*w+1024) :
    (L+1)*(L+2)+3≤2^(2*(w/100000)) := by
  let a := w/100000
  have ah : 1000000000000≤a := by dsimp [a,minWidth] at *; omega
  have wh : w<100000*(a+1) := by dsimp [a]; omega
  have h : 2*(L+2)≤2000000*a := by omega
  have h' := h.trans (Nat.mul_le_mul_right a (show 2000000≤a by omega))
  have k : (L+1)*(L+2)+3≤ (2*(L+2))*(2*(L+2)) := by nlinarith
  have S := pow_sq a (show 4≤a by omega)
  change _ ≤ 2^(2*a)
  rw [Nat.mul_comm 2 a,pow_mul,pow_two]
  exact k.trans (Nat.mul_le_mul h' h' |>.trans (Nat.mul_le_mul S S))

theorem budget_slack (w L K E D : ℕ) (hw : minWidth≤w) (hL : 2*L≤15*w+1024)
    (frac : 10000*K≤4009*w) (hD : 2^w≤D)
    (error : E≤1+(L+1)*((L+2)*2^K)) :
    E<D ∧ L+4*w+12+1+costBudget E≤costBudget D := by
  let a := 2*(w/100000)
  have hE : E+2≤((L+1)*(L+2)+3)*2^K := by
    have pos : 0<(2:ℕ)^K := by positivity
    have p : 3≤3*(2:ℕ)^K := Nat.le_mul_of_pos_right _ pos
    rw [add_mul,Nat.mul_assoc]
    omega
  have err : E+2≤2^(a+K) := by
    rw [pow_add]
    exact hE.trans (Nat.mul_le_mul_right _ (absorb w L hw hL))
  have aL : a+K≤w := by dsimp [a]; omega
  have eLT : E<D := by
    have he := err.trans ((Nat.pow_le_pow_right (by decide) aL).trans hD)
    omega
  have el : level E≤a+K := level_of_cap _ _ err
  have dl : w≤level D := (Nat.le_log2 (by omega : D+2≠0)).mpr (hD.trans (by omega))
  have hw' : 100000000000000000≤w := hw
  constructor
  · exact eLT
  · unfold costBudget
    dsimp [a] at el
    omega

theorem gap_witnesses (w₀ : ℕ) (hw₀ : minWidth≤w₀) (D : ℕ) (hp : 0<D) :
    ∃ s≤costBudget D+8*cutoff w₀, Witness s D := by
  let B := 8*cutoff w₀
  have all := exact_repair_from_approximation 1 B (cutoff w₀) costBudget (by
    intro D _ hD
    dsimp [B]; omega) (by
    intro D dp dc
    have Dl : w₀+7≤D.log2 := (Nat.le_log2 dp.ne').mpr dc
    let W := D.log2-8
    have big0 : w₀≤W+1 := by dsimp [W]; omega
    have big := hw₀.trans big0
    have wp : 1≤W := by
      have h : 2≤minWidth := by decide
      omega
    have low : 128*2^(W+1)≤D := by
      rw [show (128:ℕ)=2^7 by decide,←pow_add,show 7+(W+1)=D.log2 by dsimp [W]; omega]
      exact (Nat.le_log2 dp.ne').mp le_rfl
    have high : D<128*2^(W+2) := by
      rw [show (128:ℕ)=2^7 by decide,←pow_add,show 7+(W+2)=D.log2+1 by dsimp [W]; omega]
      exact (Nat.log2_lt dp.ne').mp (by omega)
    obtain ⟨x,K,ord,hx,mass,frac,ov⟩ := exists_supports (W+1) ⟨by omega,big⟩
    obtain ⟨L,E,T,card,last,hL,hE,gap⟩ :=
      GuardedExactSpectrum.approximate x ord wp D K hx mass low high ov
    have lo : 2^(W+1)≤D := le_trans (by omega) low
    obtain ⟨lt,bud⟩ := budget_slack (W+1) L K E D big hL frac lo hE
    refine ⟨_,E,lt,GuardedExactSpectrum.witness T card last (D-E) (by omega),?_⟩
    simp only [one_mul]
    by_cases z : E=0
    · exact Or.inl ⟨z,by omega⟩
    · exact Or.inr ⟨Nat.pos_of_ne_zero z,bud⟩)
  simpa [B] using all D hp

theorem exact_pairs (w₀ : ℕ) (hw₀ : minWidth≤w₀) (n r : ℕ)
    (h : 2≤min n r)
    (bound : n≠r → costBudget (max n r-min n r)+8*cutoff w₀≤min n r) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  rcases lt_trichotomy n r with lt|rfl|lt
  · have b := bound (by omega)
    rw [max_eq_right (by omega),min_eq_left (by omega)] at b
    obtain ⟨s,hs,w⟩ := gap_witnesses w₀ hw₀ (r-n) (by omega)
    have t := minPair_after_pad s (r-n) n w (hs.trans b)
    rwa [show n+(r-n)=r by omega] at t
  · exact diagonal n (by simpa using h)
  · have b := bound (by omega)
    rw [max_eq_left (by omega),min_eq_right (by omega)] at b
    obtain ⟨s,hs,w⟩ := gap_witnesses w₀ hw₀ (n-r) (by omega)
    have t := minPair_after_flip s (n-r) r w (hs.trans b)
    rwa [show r+(n-r)=n by omega] at t

theorem explicit_interval (w₀ : ℕ) (hw₀ : minWidth≤w₀) (n r : ℕ)
    (nLarge : 8*cutoff w₀+40≤n)
    (hr : costBudget n+8*cutoff w₀≤r)
    (cap : r+2≤2^(5*(n-8*cutoff w₀)/96)) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  have pos : 0<cutoff w₀ := by unfold cutoff; positivity
  apply exact_pairs w₀ hw₀ n r (le_min (by omega) (by omega))
  intro ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [max_eq_right lt.le,min_eq_left lt.le]
    have D : (r-n)+2 ≤ 2^(5*(n-8*cutoff w₀)/96) := by omega
    have k := level_of_cap (r-n) _ D
    unfold costBudget
    omega
  · rw [max_eq_left lt.le,min_eq_right lt.le]
    have H := cost_mono (show n-r≤n by omega)
    omega

theorem absolute_gap :
    ∃ B : ℕ, ∀ D : ℕ, 0<D →
      ∃ s≤96*(D+2).log2/5+B, ∃ K : Bits,
        Valid K ∧ isMinimum K s ∧ isMinimum (rev K) (s+D) := by
  have th : ∃ w₀, minWidth≤w₀ := ⟨minWidth,le_rfl⟩
  obtain ⟨w₀,hw₀⟩ := th
  refine ⟨8*cutoff w₀,?_⟩
  intro D hp
  obtain ⟨s,b,w⟩ := gap_witnesses w₀ hw₀ D hp
  exact ⟨s,b,witness_minima w⟩

theorem absolute_interval :
    ∃ B : ℕ, ∀ n r : ℕ,
      B+40≤n → 96*(n+2).log2/5+B≤r → r+2≤2^(5*(n-B)/96) →
      ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) r := by
  have th : ∃ w₀, minWidth≤w₀ := ⟨minWidth,le_rfl⟩
  obtain ⟨w₀,hw₀⟩ := th
  exact ⟨8*cutoff w₀,fun n r h l u => explicit_interval w₀ hw₀ n r h l u⟩

end GuardedBinaryInterval
#print axioms GuardedBinaryInterval.absolute_gap
#print axioms GuardedBinaryInterval.absolute_interval
