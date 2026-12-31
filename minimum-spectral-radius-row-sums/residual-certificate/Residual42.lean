import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
open scoped BigOperators
namespace Residual42
theorem edge (a b u v w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0≤w) :
    w*(2*u*v) ≤ w*(b/a*u^2+a/b*v^2) := by
  apply mul_le_mul_of_nonneg_left _ hw
  apply (le_of_sub_nonneg ?_)
  have he : b/a*u^2+a/b*v^2-2*u*v = (b*u-a*v)^2/(a*b) := by
    field_simp
    ring
  rw [he]
  positivity
theorem abel (r s v : ℕ → ℝ) (hs : ∀ i, s (i+1)=s i+r i) (n : ℕ) :
    (∑ i ∈ Finset.range n, r i*v i) =
      s n*v n - s 0*v 0 - ∑ i ∈ Finset.range n, s (i+1)*(v (i+1)-v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hs n]
    ring
theorem block (r s v : ℕ → ℝ) (n : ℕ) (hs : ∀ i, s (i+1)=s i+r i)
    (h0 : s 0=0) (hn : s n=0) (hp : ∀ i<n, 0≤s (i+1))
    (hv : Monotone v) : (∑ i ∈ Finset.range n, r i*v i) ≤ 0 := by
  rw [abel r s v hs n, h0, hn]
  have h : 0 ≤ ∑ i ∈ Finset.range n, s (i+1)*(v (i+1)-v i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i (Finset.mem_range.mp hi)) (sub_nonneg.mpr (hv (Nat.le_succ i)))
  linarith
theorem oneSide (l q e : ℝ) (he : 0<e)
    (h : ∀ t : ℝ, 0<t → t≤e → t*(2*l+t*q)≤0) : l≤0 := by
  by_contra! hl
  have ha : 0 < |q|+1 := by linarith [abs_nonneg q]
  let t := min e (l/(|q|+1))
  have ht : 0<t := lt_min he (div_pos hl ha)
  have hm : t*(|q|+1)≤l := (le_div_iff₀ ha).mp (min_le_right _ _)
  have hq := mul_le_mul_of_nonneg_left (neg_abs_le q) ht.le
  have hz := h t ht (min_le_left _ _)
  have hk : 0 < 2*l+t*q := by nlinarith
  exact (not_lt_of_ge hz) (mul_pos ht hk)
theorem whole (l q e : ℝ) (he : 0<e)
    (hp : ∀ t : ℝ, 0<t → t≤e → t*(2*l+t*q)≤0)
    (hm : ∀ t : ℝ, 0<t → t≤e → t*(2*(-l)+t*q)≤0) : l=0 := by
  linarith [oneSide l q e he hp, oneSide (-l) q e he hm]
end Residual42
#print axioms Residual42.edge
#print axioms Residual42.abel
#print axioms Residual42.block
#print axioms Residual42.oneSide
#print axioms Residual42.whole
