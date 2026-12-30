import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Central
open Finset
noncomputable section
namespace R73

/-- The central binomial coefficient divided by the exponential factor. -/
def centralRatio (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4^n

lemma centralRatio_succ (n : ℕ) : centralRatio (n+1) =
    ((2*(n:ℝ)+1)/(2*(n:ℝ)+2))*centralRatio n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralRatio
  rw [pow_succ]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have h' : (Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ)/((n:ℝ)+1) := by
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact h
  rw [h']
  field_simp
  ring

/-- A two-sided squared central-binomial estimate, sufficient for the direct
    overlap coefficient route. No asymptotic Stirling theorem is needed. -/
theorem centralRatio_sq_bounds (n : ℕ) :
    1 ≤ (4*(n:ℝ)+1)*(centralRatio n)^2 ∧
    ((n:ℝ)+1)*(centralRatio n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [centralRatio, Nat.centralBinom]
  | succ n ih =>
    have hden : 0 < 2*(n:ℝ)+2 := by positivity
    let r : ℝ := (2*(n:ℝ)+1)/(2*(n:ℝ)+2)
    have hlow : 4*(n:ℝ)+1 ≤ (4*(n:ℝ)+5)*r^2 := by
      dsimp [r]
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hden)]
      nlinarith
    have hupp : ((n:ℝ)+2)*r^2 ≤ (n:ℝ)+1 := by
      dsimp [r]
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hden)]
      nlinarith [show (0:ℝ) ≤ n by positivity]
    rw [centralRatio_succ]
    push_cast
    constructor
    · calc
        1 ≤ (4*(n:ℝ)+1)*(centralRatio n)^2 := ih.1
        _ ≤ ((4*(n:ℝ)+5)*r^2)*(centralRatio n)^2 :=
          mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
        _ = _ := by dsimp [r]; ring
    · calc
        _ = (((n:ℝ)+2)*r^2)*(centralRatio n)^2 := by dsimp [r]; ring
        _ ≤ ((n:ℝ)+1)*(centralRatio n)^2 :=
          mul_le_mul_of_nonneg_right hupp (sq_nonneg _)
        _ ≤ 1 := ih.2

#print axioms centralRatio_succ
#print axioms centralRatio_sq_bounds
end R73
end
