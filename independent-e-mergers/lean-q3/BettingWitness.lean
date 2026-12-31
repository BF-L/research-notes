import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BettingWitness
noncomputable section

/-- Unnormalized Q expectation, using the exact 4 by 4 weight matrix. -/
def qexpect (m : ℝ → ℝ → ℝ) : ℝ :=
  m 0 0 + m 0 2 + 4*m (1/2) (1/2) + 4*m (1/2) (3/2) +
  4*m (3/2) (1/2) + 2*m (3/2) 2 + m 2 0 + 2*m 2 (3/2)

/-- The second bet may depend arbitrarily on the first revealed grid value. -/
def terminal (capital s : ℝ) (bet : ℝ → ℝ) (i j : ℝ) : ℝ :=
  capital*(1+s*(i-1))*(1+bet i*(j-1))

/-- Every two-step strategy reading coordinate 1 first has the exact fair expectation,
even without bounds on the stakes. -/
theorem fair_forward (capital s : ℝ) (bet : ℝ → ℝ) :
    qexpect (terminal capital s bet) = 19*capital := by
  norm_num [qexpect, terminal]
  ring

/-- Reversing the adaptive reading order remains fair. -/
theorem fair_reverse (capital s : ℝ) (bet : ℝ → ℝ) :
    qexpect (fun i j => terminal capital s bet j i) = 19*capital := by
  norm_num [qexpect, terminal]
  ring

theorem fair_strategy (capital s : ℝ) (bet : ℝ → ℝ) (reverse : Bool)
    (hc : capital≤1) :
    qexpect (if reverse then fun i j => terminal capital s bet j i
      else terminal capital s bet) ≤ 19 := by
  cases reverse
  · simp only [Bool.false_eq_true, if_false]
    rw [fair_forward]
    linarith
  · simp only [if_true]
    rw [fair_reverse]
    linarith

#print axioms fair_forward
#print axioms fair_reverse
#print axioms fair_strategy
end
end BettingWitness
