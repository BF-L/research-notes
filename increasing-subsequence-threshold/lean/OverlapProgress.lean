import DisjointProgress
open Filter Finset R73Sort
open scoped Topology Classical
noncomputable section
namespace R73

/-- Overlap-only raw second-moment contribution, retaining ordered pairs. -/
def overlapSum (n k : ℕ) : ℝ :=
  ∑ s ∈ choices n k, ∑ t ∈ choices n k, if Disjoint s t then 0 else pairProb s t

/-- Exact centered second moment expressed as the covariance sum of pairs of
    position choices; disjoint pairs contribute zero. -/
theorem centered_moment_overlap (n k : ℕ) (hk : k ≤ n) :
    Moment n k 1 = ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
    (∑ s ∈ choices n k, ∑ t ∈ choices n k,
      if Disjoint s t then 0 else pairProb s t - (1/(k.factorial:ℝ))^2) := by
  rw [moment_centered_eq_raw_sub_one hk, normalized_second_moment_expansion]
  have hbase : ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
      (∑ s ∈ choices n k, ∑ t ∈ choices n k, (1/(k.factorial:ℝ))^2) = 1 := by
    have hc : (n.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hf : (k.factorial:ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, nsmul_eq_mul, choices, card_powersetCard, card_univ, Fintype.card_fin]
    field_simp
    ring
  conv_lhs => arg 2; rw [← hbase]
  rw [← mul_sub]
  apply congrArg (((k.factorial:ℝ)/(n.choose k:ℝ))^2 * ·)
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro t ht
  split
  · rename_i hd
    rw [pairProb_disjoint hd, (mem_powersetCard.mp hs).2, (mem_powersetCard.mp ht).2, pow_two, sub_self]
  · rfl

/-- Sufficient bound, reducing the analytic work to the overlap-sum estimate
    (Pinsky's inequality (3.4)). -/
theorem centered_moment_le_overlap (n k : ℕ) (hk : k ≤ n) :
    Moment n k 1 ≤ ((k.factorial:ℝ)/(n.choose k:ℝ))^2 * overlapSum n k := by
  rw [centered_moment_overlap n k hk]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold overlapSum
  apply sum_le_sum
  intro s hs
  apply sum_le_sum
  intro t ht
  split_ifs <;> linarith [sq_nonneg (1/(k.factorial:ℝ))]

#print axioms centered_moment_overlap
#print axioms centered_moment_le_overlap
end R73
end
