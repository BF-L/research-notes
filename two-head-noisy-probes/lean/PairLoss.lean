import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace AttnProbes

theorem pairLossAt {α : Type*} (f g a : α → ℝ) (x : α)
    (δ L₁ L₂ : ℝ) (sep : δ ≤ |f x - g x|)
    (left : |f x - a x| ≤ L₁) (right : |g x - a x| ≤ L₂) :
    δ ≤ L₁ + L₂ := by
  have tri : |f x - g x| ≤ |f x - a x| + |g x - a x| := by
    rw [abs_sub_comm (g x) (a x)]
    exact abs_sub_le (f x) (a x) (g x)
  exact sep.trans (tri.trans (add_le_add left right))

theorem pairedRiskBound {δ mass R : ℝ}
    (integrated : mass * δ ≤ R + R) :
    mass * δ / 2 ≤ R := by
  linarith only [integrated]

#check pairLossAt
#print axioms pairLossAt
#check pairedRiskBound
#print axioms pairedRiskBound

end AttnProbes
