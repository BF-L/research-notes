import Mathlib.Algebra.BigOperators.Ring.Finset
import PointMassProgress
import Mathlib.Data.Nat.Choose.Vandermonde
open Finset
noncomputable section
namespace R73

/-- Squared binomial coefficients sum to the central coefficient. -/
theorem choose_sq_sum (t : ℕ) : ∑ l ∈ range (t+1), t.choose l ^ 2 = Nat.centralBinom t := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro l hl
  rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hl)),pow_two]

/-- Normalization of each probability mass distribution. -/
theorem gapMass_total (t : ℕ) : ∑ l ∈ range (t+1), gapMass t l = 1 := by
  simp only [gapMass, div_eq_mul_inv, ← sum_mul]
  have h : (∑ l ∈ range (t+1), (t.choose l:ℝ)^2) = (Nat.centralBinom t:ℝ) := by
    exact_mod_cast choose_sq_sum t
  rw [h, mul_inv_cancel₀ (by exact_mod_cast Nat.centralBinom_ne_zero t)]

lemma gapMass_zero_of_lt {t l : ℕ} (h : t < l) : gapMass t l = 0 := by
  simp [gapMass,Nat.choose_eq_zero_of_lt h]

theorem gapMass_total_padded {t M : ℕ} (ht : t ≤ M) :
    ∑ l ∈ range (M+1), gapMass t l = 1 := by
  rw [← gapMass_total t]
  apply Eq.symm
  apply sum_subset (range_mono (Nat.succ_le_succ ht))
  intro l hl hlt
  exact gapMass_zero_of_lt (by simp only [mem_range, not_lt] at hlt; omega)

#print axioms choose_sq_sum
#print axioms gapMass_total
#print axioms gapMass_total_padded
end R73
end
