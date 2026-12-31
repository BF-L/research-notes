import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AttnProbes

/-- Cleared numerator identity for the two-pole rational perturbation. -/
theorem clearedPerturbation (a b c z p₀ p₁ p₂ : ℝ) :
    let W := a^2 - a*b + c
    let WA := p₀ + a^2*p₂ - a*p₁
    let WB := WA - W*p₂
    let WC := (b-a)*WA + W*(a*p₂-p₁)
    WA*(z^2+b*z+c) - (z+a)*(WB*z+WC) = W*(p₂*z^2+p₁*z+p₀) := by
  dsimp
  ring

/-- Quadratic evaluation at -1 from evaluations at 1,2,3. -/
theorem lagrangeMinusOne (p₀ p₁ p₂ : ℝ) :
    let P := fun z : ℝ => p₂*z^2+p₁*z+p₀
    P (-1) = 6*P 1 - 8*P 2 + 3*P 3 := by
  dsimp
  ring

/-- Cross-multiplying a two-head mixture gives its rational normal form numerator. -/
theorem rationalNumerator (t w s r : ℝ) :
    w*t*(t+r) + (1-w)*t*(t+s) =
      t*(t + w*r + (1-w)*s) := by ring

/-- A midpoint noisily agrees with both responses if their gap is at most twice epsilon. -/
theorem midpointNoise (f g ε : ℝ) (h : |f-g| ≤ 2*ε) :
    |(f+g)/2-f| ≤ ε ∧ |(f+g)/2-g| ≤ ε := by
  have h₁ : -(2*ε) ≤ f-g := (abs_le.mp h).1
  have h₂ : f-g ≤ 2*ε := (abs_le.mp h).2
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

#print axioms clearedPerturbation
#print axioms lagrangeMinusOne
#print axioms rationalNumerator
#print axioms midpointNoise

end AttnProbes
