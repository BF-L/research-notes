import Residual42
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace Residual42
theorem matrixBound {ι : Type*} (s : Finset ι) (T : ι → ι → ℝ) (x y : ι → ℝ)
    (sym : ∀ i ∈ s, ∀ j ∈ s, T i j = T j i)
    (nn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ T i j) (px : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ∑ j ∈ s, T i j * (y i * y j)) ≤
    ∑ i ∈ s, (∑ j ∈ s, T i j * x j) * (y i)^2 / x i := by
  let w := fun i j => T i j * x j * (y i)^2 / x i
  have eq (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      2 * (T i j * (y i * y j)) ≤ w i j + w j i := by
    have h := edge _ _ (y i) (y j) _ (px i hi) (px j hj) (nn i hi j hj)
    unfold w
    rw [← sym i hi j hj]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have h := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) (eq i hi)
  have sw : (∑ i ∈ s, ∑ j ∈ s, w j i) = ∑ i ∈ s, ∑ j ∈ s, w i j := sum_comm
  simp only [sum_add_distrib, ← mul_sum, sw] at h
  have idw (i : ι) : (∑ j ∈ s, T i j * x j) * (y i)^2 / x i = ∑ j ∈ s, w i j := by
    simp only [w, div_eq_mul_inv, sum_mul]
  simp_rw [idw]
  linarith only [h]
theorem residualBound {ι : Type*} (s : Finset ι) (T : ι → ι → ℝ) (x y : ι → ℝ) (l : ℝ)
    (sym : ∀ i ∈ s, ∀ j ∈ s, T i j = T j i)
    (nn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ T i j) (px : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, ∑ j ∈ s, T i j * (y i * y j)) - l * (∑ i ∈ s, (y i)^2) ≤
    ∑ i ∈ s, ((∑ j ∈ s, T i j * x j) - l * x i) * ((y i)^2 / x i) := by
  apply (sub_le_sub (matrixBound s T x y sym nn px) (le_refl (l * ∑ i ∈ s, (y i)^2))).trans_eq
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hp := px i hi
  field_simp
  <;> ring
end Residual42
#print axioms Residual42.residualBound
#print axioms Residual42.matrixBound
