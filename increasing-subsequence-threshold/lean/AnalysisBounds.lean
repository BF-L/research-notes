import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace R73.Analysis

theorem bandLoss {k n : ℝ} (hk : 400 ≤ k) (hn : k ≤ n) :
    4/Real.sqrt k + 3/n + 1/(2*Real.sqrt 3) < 1/2 := by
  have h : (20:ℝ) ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
  have ht : (12/7:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ)<20) h
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ)<400) (hk.trans hn)
  have h₃ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2*(12/7:ℝ))
    (show 2*(12/7:ℝ) ≤ 2*Real.sqrt 3 by linarith)
  linarith

end R73.Analysis

#print axioms R73.Analysis.bandLoss
