import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace Overlap97

noncomputable def term (r : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ)+1) * r^j / ((j/2).factorial : ℝ)
noncomputable def env (C : ℝ) (m : ℕ) : ℝ :=
  (2*C^2)^m / (m.factorial : ℝ)

theorem odd (C r : ℝ) (hr : 0 ≤ r) (h : r ≤ C) (m : ℕ) :
    term r (2*m+1) ≤ (2*r) * env C m := by
  have hc : 0 ≤ C := hr.trans h
  have hm : (m : ℝ)+1 ≤ (2 : ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
  have hp := pow_le_pow_left₀ (sq_nonneg r) (show r^2 ≤ C^2 by gcongr) m
  unfold term env
  rw [show (2*m+1)/2 = m by omega, pow_add, pow_mul, mul_pow]
  push_cast
  simp only [pow_one]
  calc
    _ = (2*r) * (((m : ℝ)+1)* (r^2)^m / (m.factorial : ℝ)) := by ring
    _ ≤ _ := by gcongr

theorem even (C r : ℝ) (hr : 0 ≤ r) (h : r ≤ C) (m : ℕ) :
    term r (2*m+2) ≤ (3*C*r) * env C m := by
  have hc : 0 ≤ C := hr.trans h
  have hsq : r^2 ≤ 2*C^2 := by nlinarith [show r^2 ≤ C^2 by gcongr, sq_nonneg C]
  unfold term env
  rw [show (2*m+2)/2 = m+1 by omega, Nat.factorial_succ, pow_add, pow_mul]
  push_cast
  have hm : 0 < (m : ℝ)+1 := by positivity
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have he : (2*(m : ℝ)+2+1) / ((m : ℝ)+1) ≤ 3 := by
    apply (div_le_iff₀ hm).2
    linarith
  calc
    _ = ((2*(m : ℝ)+2+1) / ((m : ℝ)+1)) * r * r *
      ((r^2)^m / (m.factorial : ℝ)) := by field_simp; ring
    _ ≤ 3 * C * r * ((2*C^2)^m / (m.factorial : ℝ)) := by gcongr
    _ = _ := by ring

theorem finite_window (C r : ℝ) (hr : 0 ≤ r) (h : r ≤ C) (N : ℕ) :
    (∑ i ∈ Finset.range N, C * term r (i+1)) ≤
      C*(2+3*C)*r * (∑' m : ℕ, env C m) := by
  have hc : 0 ≤ C := hr.trans h
  let A := C*(2+3*C)*r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have pairSum (n : ℕ) :
      (∑ i ∈ Finset.range (2*n), C * term r (i+1)) ≤
        A * ∑ m ∈ Finset.range n, env C m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have ho := mul_le_mul_of_nonneg_left (odd C r hr h n) hc
      have he := mul_le_mul_of_nonneg_left (even C r hr h n) hc
      dsimp [A] at *
      linarith only [ih, ho, he]
  calc
    _ ≤ ∑ i ∈ Finset.range (2*N), C * term r (i+1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro i _ _
      unfold term
      positivity
    _ ≤ A * ∑ m ∈ Finset.range N, env C m := pairSum N
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.summable_pow_div_factorial (2*C^2)).sum_le_tsum _
        (by intro i _; unfold env; positivity)) hA

theorem eventually_half (C k n : ℝ) (hC : 0 ≤ C) (hk : 0 ≤ k) (hn : 0 < n)
    (hN : 32*C^4 ≤ n) (hr : k^2 * Real.sqrt k / n ≤ C) :
    k^2 / n ≤ 1/2 := by
  by_contra! h
  have hkn : n < 2*k^2 := by
    have hh := (lt_div_iff₀ hn).1 h
    linarith
  have hkc : 4*C^2 < k := by
    by_contra! hb
    have := pow_le_pow_left₀ hk hb 2
    nlinarith
  have hs : 2*C < Real.sqrt k := by
    by_contra! hb
    have := pow_le_pow_left₀ (Real.sqrt_nonneg k) hb 2
    rw [Real.sq_sqrt hk] at this
    nlinarith
  have hu : C < (k^2/n) * Real.sqrt k := by
    calc
      C = (1/2) * (2*C) := by ring
      _ ≤ (1/2) * Real.sqrt k := by gcongr
      _ < (k^2/n) * Real.sqrt k :=
        mul_lt_mul_of_pos_right h ((mul_nonneg (by norm_num) hC).trans_lt hs)
  rw [div_mul_eq_mul_div] at hu
  exact (not_lt_of_ge hr) hu

#print axioms odd
#print axioms even
#print axioms finite_window
#print axioms eventually_half
end Overlap97
