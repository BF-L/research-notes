import GlobalGroupingProgress
import EnvelopeBridgeProgress
open Filter
open scoped Topology
namespace R73

/-- The sole remaining combinatorial obligation in the private proof DAG. -/
def CanonicalInterlaceBound : Prop :=
  ∀ k j : ℕ, 1≤j → j≤k → canonicalChainSum (2*k-j) k ≤ interlaceWeight j (k-j)

theorem groupedOverlap_of_canonical (h : CanonicalInterlaceBound) : GroupedOverlapBound := by
  intro n k _
  exact overlapSum_le_groupedInterlace_of_canonical h n k

theorem smallMoment_of_canonical (h : CanonicalInterlaceBound) {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) : SmallMoment K :=
  smallMoment_of_grouped_overlap (groupedOverlap_of_canonical h) hk

theorem windowMoment_of_canonical (h : CanonicalInterlaceBound) {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) : WindowMoment K :=
  windowMoment_of_grouped_overlap (groupedOverlap_of_canonical h) hk

theorem weak_iff_of_canonical (h : CanonicalInterlaceBound) {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    NormalizedConvergence K 1 ↔ Tendsto (fun n => scale n (K n)) atTop (𝓝 0) :=
  weak_iff_of_grouped_overlap (groupedOverlap_of_canonical h) hk

theorem zero_iff_of_canonical (h : CanonicalInterlaceBound) {K : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) :
    NormalizedConvergence K 0 ↔ Tendsto (fun n => scale n (K n)) atTop atTop :=
  zero_iff_of_grouped_overlap (groupedOverlap_of_canonical h) hk

#print axioms groupedOverlap_of_canonical
#print axioms smallMoment_of_canonical
#print axioms windowMoment_of_canonical
#print axioms weak_iff_of_canonical
#print axioms zero_iff_of_canonical
#check weak_iff_of_canonical
#check zero_iff_of_canonical
end R73
