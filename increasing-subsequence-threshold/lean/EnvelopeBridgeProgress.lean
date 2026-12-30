import NormalizedWindowProgress
import CoeffProgress
import OverlapProgress
import Overlap97

open Filter Finset R73Sort
open scoped Topology Classical
noncomputable section
namespace R73

/-- Sole remaining grouped overlap counting obligation. The index i+1 is the
    positive overlap size. No moment or limit premise is built into it. -/
def GroupedOverlapBound : Prop :=
  ∀ n k : ℕ, k ≤ n → overlapSum n k ≤
    ∑ i ∈ Finset.range k,
      (n.choose (2*k-(i+1)):ℝ) * interlaceWeight (i+1) (k-(i+1)) /
        ((2*k-(i+1)).factorial:ℝ)

/-- A concrete normalized overlap term composes with Zhongli's fully checked
    squared weight estimate. -/
theorem actual_normalized_overlap_le_term (n k j : ℕ)
    (hj : j ≤ k) (hj1 : 1 ≤ j) (hk : k ≤ n) (hw : 2*k ≤ n+2) :
    ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
      ((n.choose (2*k-j):ℝ)*interlaceWeight j (k-j)/((2*k-j).factorial:ℝ)) ≤
       10*Overlap97.term (rho n k) j := by
  have h := normalized_overlap_from_sq_bound n k j hj hj1 hk hw
    (interlaceWeight j (k-j)) (interlaceWeight_nonneg j (k-j))
    (interlaceWeight_sq_bound j k hj1 hj)
  simpa [Overlap97.term, rho, mul_div_assoc, mul_assoc] using h

/-- Finite window bound obtained by plugging the actual normalized overlap
    estimate into C05's existing summation theorem. -/
theorem finite_overlap_window (hgroup : GroupedOverlapBound)
    (n k : ℕ) (hk : k ≤ n) (hw : 2*k ≤ n+2) (C : ℝ)
    (hc : 10 ≤ C) (hρ : rho n k ≤ C) :
    Moment n k 1 ≤ C*(2+3*C)*(rho n k)*(∑' m : ℕ, Overlap97.env C m) := by
  have hr : 0 ≤ rho n k := by unfold rho; positivity
  calc
    _ ≤ ((k.factorial:ℝ)/(n.choose k:ℝ))^2 * overlapSum n k :=
      centered_moment_le_overlap n k hk
    _ ≤ ((k.factorial:ℝ)/(n.choose k:ℝ))^2 *
        (∑ i ∈ Finset.range k, (n.choose (2*k-(i+1)):ℝ) *
          interlaceWeight (i+1) (k-(i+1)) / ((2*k-(i+1)).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (hgroup n k hk) (sq_nonneg _)
    _ ≤ ∑ i ∈ Finset.range k, C * Overlap97.term (rho n k) (i+1) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have his := Finset.mem_range.mp hi
      apply le_trans (actual_normalized_overlap_le_term n k (i+1)
        (by omega) (by omega) hk hw)
      apply mul_le_mul_of_nonneg_right hc
      unfold Overlap97.term
      positivity
    _ ≤ _ := Overlap97.finite_window C (rho n k) hr hρ k

theorem envelope_of_grouped_overlap (hgroup : GroupedOverlapBound) : MomentEnvelope := by
  intro C hC
  let D := max C 10
  have hD : 10 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := by linarith
  have hB : 0 ≤ D*(2+3*D)*(∑' m : ℕ, Overlap97.env D m) := by
    have hs : 0 ≤ ∑' m : ℕ, Overlap97.env D m := tsum_nonneg (fun i => by unfold Overlap97.env; positivity)
    positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max 1 (32*D^4))
  refine ⟨D*(2+3*D)*(∑' m : ℕ, Overlap97.env D m), hB,N,?_⟩
  intro n k hn hkpos hk hρ
  have hρD : rho n k ≤ D := hρ.trans (le_max_left _ _)
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := (le_max_left _ _).trans (hN.trans hnR)
  have hn' : (0:ℝ) < n := by linarith
  have hn32 : 32*D^4 ≤ (n:ℝ) := (le_max_right _ _).trans (hN.trans hnR)
  have hs := Overlap97.eventually_half D (k:ℝ) (n:ℝ)
    hD0 (by positivity) hn' hn32 hρD
  have hsq : (k:ℝ)^2 ≤ (n:ℝ)/2 := by
    have h := (div_le_iff₀ hn').mp hs
    linarith
  have hwR : (2:ℝ)*(k:ℝ) ≤ (n:ℝ)+2 := by
    nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hw : 2*k ≤ n+2 := by exact_mod_cast hwR
  have he := finite_overlap_window hgroup n k hk hw D hD hρD
  calc
    _ ≤ _ := he
    _ = _ := by ring

theorem smallMoment_of_grouped_overlap (hgroup : GroupedOverlapBound)
    {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    SmallMoment K := smallMoment_of_envelope (envelope_of_grouped_overlap hgroup) hk

theorem windowMoment_of_grouped_overlap (hgroup : GroupedOverlapBound)
    {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    WindowMoment K := windowMoment_of_envelope (envelope_of_grouped_overlap hgroup) hk

theorem weak_iff_of_grouped_overlap (hgroup : GroupedOverlapBound)
    {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    NormalizedConvergence K 1 ↔ Tendsto (fun n => scale n (K n)) atTop (𝓝 0) :=
  weak_iff_given_smallMoment hk (smallMoment_of_grouped_overlap hgroup hk)

theorem zero_iff_of_grouped_overlap (hgroup : GroupedOverlapBound)
    {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    NormalizedConvergence K 0 ↔ Tendsto (fun n => scale n (K n)) atTop atTop :=
  zero_iff_given_windowMoment hk (windowMoment_of_grouped_overlap hgroup hk)

#print axioms actual_normalized_overlap_le_term
#print axioms finite_overlap_window
#print axioms envelope_of_grouped_overlap
#print axioms smallMoment_of_grouped_overlap
#print axioms windowMoment_of_grouped_overlap
#print axioms weak_iff_of_grouped_overlap
#print axioms zero_iff_of_grouped_overlap

end R73
end
