import ConvolutionProgress
open Finset
open scoped Classical
noncomputable section
namespace R73

/-- A largest block gives the uniform gain sqrt((j+1)/(k+1)), even when k=j. -/
theorem gapConvolution_largest_bound (j k M N : ℕ) (t : Fin (j+1) → ℕ)
    (ht : ∀ i, t i ≤ M) (hj : j ≤ k) (hsum : ∑ i, t i = 2*(k-j)) :
    gapConvolution j M N t ≤ 4 * Real.sqrt ((j:ℝ)+1) / Real.sqrt ((k:ℝ)+1) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (univ : Finset (Fin (j+1))) t univ_nonempty
  have hsumle : ∑ r, t r ≤ (j+1)*t i := by
    calc
      _ ≤ ∑ r : Fin (j+1), t i := sum_le_sum fun r hr => hm r hr
      _ = _ := by simp
  rw [hsum] at hsumle
  have hprod : k+1 ≤ (j+1)*(t i + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hs : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt ((j:ℝ)+1)*Real.sqrt ((t i:ℝ)+1) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hprod
  have hnext : 4 / Real.sqrt ((t i:ℝ)+1) ≤ 4 * Real.sqrt ((j:ℝ)+1) / Real.sqrt ((k:ℝ)+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hs]
  exact (gapConvolution_bound j M N t ht i).trans hnext

/-- Raw combinatorial weights of a fixed gap-size profile. -/
def gapWeight (j M N : ℕ) (t : Fin (j+1) → ℕ) : ℝ :=
    ∑ f : Fin (j+1) → Fin (M+1), if (∑ i, (f i:ℕ)) = N then
      ∏ i, ((t i).choose (f i:ℕ):ℝ)^2 else 0

theorem gapWeight_eq_convolution (j M N : ℕ) (t : Fin (j+1) → ℕ) :
    gapWeight j M N t = (∏ i, (Nat.centralBinom (t i):ℝ))*gapConvolution j M N t := by
  unfold gapWeight gapConvolution
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  split_ifs
  · rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold gapMass
    have hc : (Nat.centralBinom (t i):ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (t i)
    field_simp
  · rw [mul_zero]

/-- For every admissible fixed gap profile, impose the shared-sum constraint with
    the necessary inverse square-root gain. -/
theorem gapWeight_bound (j k M N : ℕ) (t : Fin (j+1) → ℕ)
    (ht : ∀ i, t i ≤ M) (hj : j ≤ k) (hsum : ∑ i, t i = 2*(k-j)) :
    gapWeight j M N t ≤ (∏ i, (Nat.centralBinom (t i):ℝ)) *
      (4 * Real.sqrt ((j:ℝ)+1) / Real.sqrt ((k:ℝ)+1)) := by
  rw [gapWeight_eq_convolution]
  apply mul_le_mul_of_nonneg_left (gapConvolution_largest_bound j k M N t ht hj hsum)
  exact prod_nonneg fun i _ => by positivity

#print axioms gapConvolution_largest_bound
#print axioms gapWeight_eq_convolution
#print axioms gapWeight_bound
end R73
end
