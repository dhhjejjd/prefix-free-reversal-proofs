import Mathlib.Tactic

namespace DenseSelectorNumbers

theorem exact_entropy_comparison :
    (7:ℕ)^1000 < (2:ℕ)^594 * (6:ℕ)^857 := by decide +kernel

theorem induction_slack :
    47+(116:ℚ)*(594/1000)<116 := by norm_num

theorem density_margin : (1:ℚ)/7 < 143/1000 := by norm_num

end DenseSelectorNumbers
#print axioms DenseSelectorNumbers.exact_entropy_comparison
#print axioms DenseSelectorNumbers.induction_slack
