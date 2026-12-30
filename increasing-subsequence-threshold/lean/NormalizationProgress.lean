import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace R73

/-- Descending-factorial normalization for overlap size j. The inequality
    remains valid even when 2*k-j > n, when its left side vanishes. -/
theorem desc_overlap_mul_le (n k j : ℕ) (hj : j ≤ k) (hk : k ≤ n) :
    n.descFactorial (2*k-j) * (n-k+1)^j ≤ (n.descFactorial k)^2 := by
  have h1 := Nat.descFactorial_mul_descFactorial (n := n) (k := k)
    (m := 2*k-j) (show k ≤ 2*k-j by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (n := n) (k := k-j)
    (m := k) (by omega)
  rw [show 2*k-j-k = k-j by omega] at h1
  rw [show k-(k-j) = j by omega] at h2
  have h3 : (n-k+1)^j ≤ (n-(k-j)).descFactorial j := by
    apply le_trans (Nat.pow_le_pow_left _ j) (Nat.pow_sub_le_descFactorial _ _)
    omega
  have h4 := Nat.descFactorial_le (k-j) (Nat.sub_le n k)
  calc
    _ = ((n-k).descFactorial (k-j) * n.descFactorial k) * (n-k+1)^j := by rw [h1]
    _ ≤ (n.descFactorial (k-j) * n.descFactorial k) *
        (n-(k-j)).descFactorial j := Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) h3
    _ = (n.descFactorial k)^2 := by rw [pow_two, ← h2]; ac_rfl

/-- Real-valued version convenient for moment estimates. -/
theorem desc_overlap_ratio_le (n k j : ℕ) (hj : j ≤ k) (hk : k ≤ n) :
    (n.descFactorial (2*k-j):ℝ)/(n.descFactorial k:ℝ)^2 ≤
        1 / ((n-k+1 : ℕ):ℝ)^j := by
  have hp : (0:ℝ) < (n.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => (Nat.not_lt_of_ge hk) (Nat.descFactorial_eq_zero_iff_lt.mp h))
  have hq : (0:ℝ) < ((n-k+1 : ℕ):ℝ)^j := by positivity
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hq).2
  simpa using (show ((n.descFactorial (2*k-j):ℝ) * ((n-k+1:ℕ):ℝ)^j ≤
      (n.descFactorial k:ℝ)^2) by exact_mod_cast desc_overlap_mul_le n k j hj hk)

/-- For the usual small/critical-k window, the denominator can be
    replaced by n/2 without introducing an unknown constant. -/
theorem desc_overlap_ratio_le_two_div (n k j : ℕ) (hj : j ≤ k) (hk : k ≤ n)
    (hn : 0 < n) (hw : 2*k ≤ n+2) :
    (n.descFactorial (2*k-j):ℝ)/(n.descFactorial k:ℝ)^2 ≤
        (2/(n:ℝ))^j := by
  apply le_trans (desc_overlap_ratio_le n k j hj hk)
  rw [← one_pow j, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (0:ℝ) < ((n-k+1:ℕ):ℝ) := by positivity
  apply (div_le_div_iff₀ hq hn').2
  push_cast [Nat.cast_sub hk]
  have hw' : (2:ℝ) * (k:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hw
  linarith

/-- The exact normalized probability coefficient, written as two falling-factorial
    ratios. W may be an arbitrary interlacing weight. -/
theorem normalized_overlap_term_eq (n k j : ℕ) (hj : j ≤ k) (hk : k ≤ n)
    (W : ℝ) :
    ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
      ((n.choose (2*k-j):ℝ) * W / ((2*k-j).factorial:ℝ)) =
    ((n.descFactorial (2*k-j):ℝ)/(n.descFactorial k:ℝ)^2) *
      (((2*k).descFactorial j:ℝ)/(Nat.centralBinom k:ℝ))^2 * W := by
  have hc : (n.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  have hlf : ((2*k-j).factorial:ℝ) ≠ 0 := by positivity
  have hb : (Nat.centralBinom k:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hdf : ((2*k-j).factorial:ℝ) * ((2*k).descFactorial j:ℝ) =
      ((2*k).factorial:ℝ) := by exact_mod_cast
        (Nat.factorial_mul_descFactorial (n := 2*k) (k := j) (by omega))
  have hcf : (Nat.centralBinom k:ℝ) * (k.factorial:ℝ) * (k.factorial:ℝ) =
      ((2*k).factorial:ℝ) := by
    exact_mod_cast (show Nat.centralBinom k * k.factorial * k.factorial =
        (2*k).factorial by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
      exact Nat.add_choose_mul_factorial_mul_factorial k k)
  have hdfr : ((2*k).descFactorial j:ℝ) =
      (Nat.centralBinom k:ℝ)*(k.factorial:ℝ)^2/((2*k-j).factorial:ℝ) := by
    apply (eq_div_iff hlf).2
    rw [mul_comm]
    rw [hdf, pow_two]
    nlinarith only [hcf]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [hdfr]
  field_simp
  ring

/-- A bound for one overlap term using only j ≤ k ≤ n and W ≥ 0.
    The overlap j=0 case is valid as well. -/
theorem normalized_overlap_term_le (n k j : ℕ) (hj : j ≤ k) (hk : k ≤ n)
    (W : ℝ) (hW : 0 ≤ W) :
    ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
      ((n.choose (2*k-j):ℝ) * W / ((2*k-j).factorial:ℝ)) ≤
    (1 / ((n-k+1:ℕ):ℝ)^j) *
      ((((2*k:ℕ):ℝ)^j)/(Nat.centralBinom k:ℝ))^2 * W := by
  rw [normalized_overlap_term_eq n k j hj hk]
  apply mul_le_mul_of_nonneg_right _ hW
  apply mul_le_mul (desc_overlap_ratio_le n k j hj hk) _ (sq_nonneg _) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow (2*k) j

#print axioms normalized_overlap_term_eq
#print axioms normalized_overlap_term_le
#print axioms desc_overlap_mul_le
#print axioms desc_overlap_ratio_le
#print axioms desc_overlap_ratio_le_two_div

end R73
