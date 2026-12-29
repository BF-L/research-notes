import Threshold
open Filter Finset R73Sort
open scoped Topology
noncomputable section
namespace R73

def Moment (n k : ℕ) (a : ℝ) : ℝ :=
  ∑ q : R73Sort.Ω n, P q * (L k q - a)^2

def SmallMoment (K : ℕ → ℕ) : Prop :=
  Tendsto (fun n => rho n (K n)) atTop (𝓝 0) →
    Tendsto (fun n => Moment n (K n) 1) atTop (𝓝 0)

def WindowMoment (K : ℕ → ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, rho n (K n) ≤ C → Moment n (K n) 0 ≤ M

theorem conditional_weak {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) (pinsky : SmallMoment K) :
    InProb K 1 ↔ Tendsto (fun n => rho n (K n)) atTop (𝓝 0) := by
  refine ⟨necessary hk, ?_⟩
  intro hr ε he
  have u := (pinsky hr).div_const (ε^2)
  rw [zero_div] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · exact Eventually.of_forall fun _ => nonneg_dev _ _ _ _
  apply Eventually.of_forall
  intro n
  rw [le_div_iff₀ (by positivity), probDev, sum_mul]
  apply sum_le_sum
  intro q _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P_pos q).le
  split
  next hq =>
    rw [one_mul]
    exact (pow_le_pow_left₀ he.le hq 2).trans_eq (sq_abs _)
  next => rw [zero_mul]; exact sq_nonneg _

lemma window_test {n k : ℕ} (hk : k ≤ n) {M : ℝ} (hM : 0 < M)
    (bound : Moment n k 0 ≤ M) : 1 / (4*M) ≤ probDev n k 0 (1/2) := by
  have a : M * (∑ q : R73Sort.Ω n, P q * L k q) ≤
      M/2 * (∑ q : R73Sort.Ω n, P q) + Moment n k 0 / 4 +
      M^2 * probDev n k 0 (1/2) := by
    unfold Moment probDev
    rw [mul_sum,mul_sum,sum_div,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    have e : M * L k q ≤ M/2 + (L k q - 0)^2/4 +
        M^2 * (if 1/2 ≤ |L k q - 0| then (1:ℝ) else 0) := by
      split
      · nlinarith [sq_nonneg (L k q - 2*M)]
      next g =>
        have b := (abs_lt.mp (lt_of_not_ge g)).2
        nlinarith [sq_nonneg (L k q)]
    nlinarith only [mul_le_mul_of_nonneg_left e (P_pos q).le]
  rw [meanL hk,P_total] at a
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hM
  linarith

theorem conditional_zero {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) (pinsky : WindowMoment K) :
    InProb K 0 ↔ Tendsto (fun n => rho n (K n)) atTop atTop := by
  refine ⟨?_,supercritical hk⟩
  intro hp
  apply tendsto_atTop.2
  intro b
  obtain ⟨M,hM,he⟩ := pinsky (max b 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have h := (hp (1/2) (by norm_num)).eventually
    (gt_mem_nhds (by positivity : 0 < 1/(4*M)))
  filter_upwards [hk,he,h] with n hkn hn hsmall
  by_contra! g
  exact not_le.mpr hsmall (window_test hkn.2 hM (hn (g.le.trans (le_max_left _ _))))

#print axioms conditional_weak
#print axioms conditional_zero
#print axioms window_test
end R73
end
