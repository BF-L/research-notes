import PipelineBridge
import CanonicalGrouping
open Filter
open scoped Topology
namespace R73

/-- Complete, unconditional canonical interlacing inequality. -/
theorem canonical_interlace_bound : CanonicalInterlaceBound :=
  R73Nibelungen.canonicalChainSum_le_interlaceWeight

/-- Pinsky's normalized second moment in the small-rho regime, with no moment
    hypothesis remaining. Only the eventual nontrivial permissible k remains. -/
theorem smallMoment {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    SmallMoment K := smallMoment_of_canonical canonical_interlace_bound hk

/-- Uniform upper bound on the normalized raw second moment in every bounded
    rho window, with no moment hypothesis remaining. -/
theorem windowMoment {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    WindowMoment K := windowMoment_of_canonical canonical_interlace_bound hk

/-- Fully checked threshold equivalence for convergence in probability to one. -/
theorem weak_iff {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    NormalizedConvergence K 1 ↔ Tendsto (fun n => scale n (K n)) atTop (𝓝 0) :=
  weak_iff_of_canonical canonical_interlace_bound hk

/-- Fully checked threshold equivalence for convergence in probability to zero. -/
theorem zero_iff {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    NormalizedConvergence K 0 ↔ Tendsto (fun n => scale n (K n)) atTop atTop :=
  zero_iff_of_canonical canonical_interlace_bound hk

#print axioms canonical_interlace_bound
#print axioms smallMoment
#print axioms windowMoment
#print axioms weak_iff
#print axioms zero_iff
#check smallMoment
#check windowMoment
#check weak_iff
#check zero_iff
end R73
