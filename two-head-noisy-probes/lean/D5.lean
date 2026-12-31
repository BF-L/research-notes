import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace AttnProbes

private theorem incompatible {M x a b : ℝ}
    (gap : 7 * (6 * a + M) ≤ 5 * (6 * b - M))
    (ha : |a - x| < (M + x) / 6)
    (hb : |b - x| < (M + x) / 6) : False := by
  linarith only [gap, (abs_lt.mp ha).1, (abs_lt.mp hb).2]

/-- One scale works simultaneously for both positive roots. -/
theorem avoidTwoRoots (M u v : ℝ) (hM : 0 < M) (_hu : 0 < u) (_hv : 0 < v) :
    ∃ k : ℝ, (k = 1 ∨ k = 2 ∨ k = 4) ∧
      (M + u) / 6 ≤ |k * M - u| ∧ (M + v) / 6 ≤ |k * M - v| := by
  by_contra h
  have bad (k : ℝ) (hk : k = 1 ∨ k = 2 ∨ k = 4) :
      |k * M - u| < (M + u) / 6 ∨ |k * M - v| < (M + v) / 6 := by
    by_cases hu : (M + u) / 6 ≤ |k * M - u|
    · exact Or.inr (lt_of_not_ge fun hv => h ⟨k, hk, hu, hv⟩)
    · exact Or.inl (lt_of_not_ge hu)
  rcases bad 1 (Or.inl rfl) with h1 | h1 <;>
    rcases bad 2 (Or.inr (Or.inl rfl)) with h2 | h2 <;>
    rcases bad 4 (Or.inr (Or.inr rfl)) with h4 | h4
  all_goals
    first
    | exact incompatible (by linarith only [hM]) h1 h2
    | exact incompatible (by linarith only [hM]) h1 h4
    | exact incompatible (by linarith only [hM]) h2 h4

#print axioms avoidTwoRoots
#check avoidTwoRoots

end AttnProbes
