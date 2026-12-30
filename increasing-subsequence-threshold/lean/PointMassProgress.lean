import CentralProgress
import Mathlib.Data.Real.Sqrt
open Finset
noncomputable section
namespace R73

lemma choose_le_twice_central (a l : ℕ) :
    (2*a+1).choose l ≤ 2*Nat.centralBinom a := by
  cases l with
  | zero => simp only [Nat.choose_zero_right]; have := Nat.centralBinom_pos a; omega
  | succ l =>
    rw [Nat.choose_succ_succ', two_mul (Nat.centralBinom a)]
    exact Nat.add_le_add (Nat.choose_le_centralBinom l a) (Nat.choose_le_centralBinom (l+1) a)

/-- Uniform squared binomial bound, covering odd and even upper indices. -/
theorem choose_sq_bound (t l : ℕ) :
    ((t:ℝ)+1)*((t.choose l:ℝ)^2 / 4^t) ≤ 2 := by
  let a := t/2
  have he : t = 2*a ∨ t = 2*a+1 := by dsimp [a]; omega
  have hb := (centralRatio_sq_bounds a).2
  have hden : (0:ℝ) < (4:ℝ)^a := by positivity
  have hpow : (4:ℝ)^(2*a) = ((4:ℝ)^a)^2 := by rw [Nat.mul_comm 2 a,pow_mul]
  have ht : ((t.choose l:ℝ)^2 / 4^t) ≤ (centralRatio a)^2 := by
    rcases he with he | he
    · rw [he,hpow,centralRatio,div_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.choose_le_centralBinom l a) 2)
        (sq_nonneg _)
    · rw [he,show (4:ℝ)^(2*a+1) = ((4:ℝ)^a)^2*4 by rw [pow_succ,hpow],centralRatio,div_pow]
      have hc : ((2*a+1).choose l:ℝ) ≤ 2*(Nat.centralBinom a:ℝ) := by
        exact_mod_cast choose_le_twice_central a l
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ ((2*a+1).choose l:ℝ)) hc 2
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ((4:ℝ)^a))]
  have hta : (t:ℝ)+1 ≤ 2*((a:ℝ)+1) := by
    rcases he with he | he <;> { rw [he]; push_cast; linarith }
  calc
    _ ≤ ((t:ℝ)+1)*(centralRatio a)^2 := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (2*((a:ℝ)+1))*(centralRatio a)^2 := mul_le_mul_of_nonneg_right hta (sq_nonneg _)
    _ ≤ 2 := by linarith only [hb]

/-- Hypergeometric point mass, used in the gap-composition bound. -/
def gapMass (t l : ℕ) : ℝ := (t.choose l:ℝ)^2 / (Nat.centralBinom t:ℝ)

theorem gapMass_nonneg (t l : ℕ) : 0 ≤ gapMass t l := by unfold gapMass; positivity

/-- Uniform bound on each squared point mass, without a division-by-zero edge case. -/
theorem gapMass_sq_bound (t l : ℕ) : ((t:ℝ)+1)*(gapMass t l)^2 ≤ 16 := by
  let v : ℝ := (t.choose l:ℝ)^2 / (4:ℝ)^t
  let b : ℝ := centralRatio t
  have hvb : gapMass t l = v / b := by
    dsimp [gapMass,v,b,centralRatio]
    field_simp
  have hb : 0 < b := by
    dsimp [b,centralRatio]
    exact div_pos (by exact_mod_cast Nat.centralBinom_pos t) (by positivity)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : (t:ℝ)+1 > 0 := by positivity
  have h1 := choose_sq_bound t l
  change ((t:ℝ)+1)*v ≤ 2 at h1
  have h2 := (centralRatio_sq_bounds t).1
  change 1 ≤ (4*(t:ℝ)+1)*b^2 at h2
  have h3 : 1 ≤ 4*((t:ℝ)+1)*b^2 := by linarith [sq_nonneg b]
  have h4 : (((t:ℝ)+1)*v)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h5 : ((t:ℝ)+1)*v^2 ≤ 16*b^2 := by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [h4, h3]
  rw [hvb,div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hb)]
  exact h5

/-- Point mass <= 4/sqrt(t+1), the form used in the direct overlap proof. -/
theorem gapMass_bound (t l : ℕ) : gapMass t l ≤ 4 / Real.sqrt ((t:ℝ)+1) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  rw [mul_comm]
  norm_num
  exact gapMass_sq_bound t l

#print axioms choose_le_twice_central
#print axioms choose_sq_bound
#print axioms gapMass_sq_bound
#print axioms gapMass_bound
end R73
end
