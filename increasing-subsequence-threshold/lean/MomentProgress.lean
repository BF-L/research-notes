import Public
open Filter Finset R73Sort
open scoped Topology Classical
noncomputable section
namespace R73

lemma moment_nonneg (n k : ℕ) (a : ℝ) : 0 ≤ Moment n k a := by
  unfold Moment
  exact sum_nonneg fun q _ => mul_nonneg (P_pos q).le (sq_nonneg _)

/-- Exact normalized raw/central second-moment identity. -/
theorem moment_centered_eq_raw_sub_one {n k : ℕ} (hk : k ≤ n) :
    Moment n k 1 = Moment n k 0 - 1 := by
  unfold Moment
  simp only [sub_zero]
  have h (q : Ω n) : P q * (L k q - 1)^2 =
      P q * (L k q)^2 - 2 * (P q * L k q) + P q := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, meanL hk, P_total]
  ring

/-- Finite upper bounds of the form `Var(Z)/(EZ)^2 ≤ B*rho` on a bounded rho
window would imply both missing moment theorems. This is a reduction, not a
proof of the finite estimate. -/
def MomentEnvelope : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ,
    ∀ n k : ℕ, n₀ ≤ n → 0 < k → k ≤ n → rho n k ≤ C →
      Moment n k 1 ≤ B * rho n k

theorem smallMoment_of_envelope (h : MomentEnvelope) {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) : SmallMoment K := by
  intro hr
  obtain ⟨B, hB, N, hN⟩ := h 1 zero_lt_one
  have upper : Tendsto (fun n => B * rho n (K n)) atTop (𝓝 0) := by
    simpa using hr.const_mul B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun n => moment_nonneg n (K n) 1
  · filter_upwards [hk, eventually_ge_atTop N,
      hr.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with n hkn hn hrn
    exact hN n (K n) hn hkn.1 hkn.2 hrn.le

theorem windowMoment_of_envelope (h : MomentEnvelope) {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) : WindowMoment K := by
  intro C hC
  obtain ⟨B, hB, N, hN⟩ := h C hC
  refine ⟨B*C+1, by positivity, ?_⟩
  filter_upwards [hk, eventually_ge_atTop N] with n hkn hn
  intro hc
  have he := hN n (K n) hn hkn.1 hkn.2 hc
  have hm := moment_centered_eq_raw_sub_one hkn.2
  linarith [mul_le_mul_of_nonneg_left hc hB]

/-- Real-valued indicator of increasing order of the positions in a subset. -/
def incIndicator {n : ℕ} (s : Finset (Fin n)) (q : Ω n) : ℝ :=
  if Inc s q then 1 else 0

theorem Z_eq_sum_incIndicator {n : ℕ} (k : ℕ) (q : Ω n) :
    (Z k q : ℝ) = ∑ s ∈ choices n k, incIndicator s q := by
  unfold Z incIndicator
  rw [sum_boole]

/-- Exact second-moment expansion over ordered pairs of position subsets;
    this is Pinsky's equation (2.1), not yet the grouped interlacing formula. -/
theorem second_moment_pair_expansion (n k : ℕ) :
    (∑ q : Ω n, P q * (Z k q : ℝ)^2) =
    ∑ s ∈ choices n k, ∑ t ∈ choices n k,
      ∑ q : Ω n, P q * (incIndicator s q * incIndicator t q) := by
  simp_rw [Z_eq_sum_incIndicator, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_comm]

/-- Pair-event probability appearing in Pinsky (2.1). -/
def pairProb {n : ℕ} (s t : Finset (Fin n)) : ℝ :=
  ∑ q : Ω n, P q * (incIndicator s q * incIndicator t q)

/-- Exact single-subset probability, by the existing sorting-fibre bijection. -/
theorem inc_probability {n : ℕ} (s : Finset (Fin n)) :
    (∑ q : Ω n, P q * incIndicator s q) = 1 / (s.card.factorial : ℝ) := by
  have fibre (q : Ω n) : ∑ p : Ω n, (if sortAt s p = q then (1:ℝ) else 0) =
      (s.card.factorial:ℝ) * incIndicator s q := by
    rw [R73Sort.fiber]
    unfold incIndicator
    split <;> simp
  have h : (∑ q : Ω n, ∑ p : Ω n, (if sortAt s p = q then (1:ℝ) else 0)) =
      (n.factorial : ℝ) := by
    rw [sum_comm]
    simp [Ω, Fintype.card_perm]
  simp_rw [fibre, ← mul_sum] at h
  simp only [P, ← mul_sum]
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hs : (s.card.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [h]

/-- Exact scale factor for the normalized raw second moment. -/
theorem normalized_second_moment_expansion (n k : ℕ) :
    Moment n k 0 = ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
    (∑ s ∈ choices n k, ∑ t ∈ choices n k, pairProb s t) := by
  unfold Moment
  simp only [sub_zero]
  have eq (q : Ω n) : P q * (L k q)^2 =
      ((k.factorial:ℝ)/(n.choose k:ℝ))^2 * (P q * (Z k q:ℝ)^2) := by
    unfold L
    ring
  simp_rw [eq, ← mul_sum, second_moment_pair_expansion]
  rfl

#print axioms inc_probability
#print axioms normalized_second_moment_expansion
#print axioms moment_centered_eq_raw_sub_one
#print axioms smallMoment_of_envelope
#print axioms windowMoment_of_envelope
#print axioms second_moment_pair_expansion
end R73
end
