import SupportGroupingProgress
import InterlaceWeightProgress
open Finset R73Sort
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace R73

def overlapPairs (n k : ℕ) := (pairChoices n k).filter fun p => ¬ Disjoint p.1 p.2

def overlapIndex {n : ℕ} (p : Finset (Fin n) × Finset (Fin n)) : ℕ := (p.1∩p.2).card-1

def overlapLayer (n k i : ℕ) := (overlapPairs n k).filter fun p => overlapIndex p = i

lemma pairProb_nonneg' {n : ℕ} (s t : Finset (Fin n)) : 0 ≤ pairProb s t := by
  rw [pairProb_eq_chainPermCount]
  positivity

lemma overlapSum_eq_pairSum (n k : ℕ) :
    overlapSum n k = ∑ p ∈ overlapPairs n k, pairProb p.1 p.2 := by
  unfold overlapSum overlapPairs pairChoices
  rw [sum_filter]
  calc
    _ = ∑ s ∈ choices n k, ∑ t ∈ choices n k, if ¬ Disjoint s t then pairProb s t else 0 := by
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      by_cases h : Disjoint s t <;> simp [h]
    _ = _ := (Finset.sum_product' (choices n k) (choices n k)
      (fun s t => if ¬ Disjoint s t then pairProb s t else 0)).symm

lemma pairChoices_cards {n k : ℕ} {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ pairChoices n k) :
    p.1.card=k ∧ p.2.card=k := by
  simpa [pairChoices,choices,mem_powersetCard] using hp

lemma overlapPair_bounds {n k : ℕ} {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ overlapPairs n k) :
    1 ≤ (p.1∩p.2).card ∧ (p.1∩p.2).card ≤ k := by
  have h := mem_filter.mp hp
  have hc := pairChoices_cards h.1
  have hne : (p.1∩p.2).card ≠ 0 := by
    intro hz
    exact h.2 (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz))
  refine ⟨by omega,?_⟩
  exact (card_le_card inter_subset_left).trans_eq hc.1

lemma overlapIndex_mem_range {n k : ℕ} {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ overlapPairs n k) :
    overlapIndex p ∈ range k := by
  have h := overlapPair_bounds hp
  unfold overlapIndex
  rw [mem_range]
  omega

lemma layer_union_card {n k i : ℕ} {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ overlapLayer n k i) :
    (p.1∪p.2).card = 2*k-(i+1) := by
  have h := mem_filter.mp hp
  have h' := mem_filter.mp h.1
  have hc := pairChoices_cards h'.1
  have hi := overlapPair_bounds h.1
  have hid := h.2
  unfold overlapIndex at hid
  have hcard := card_union_add_card_inter p.1 p.2
  omega

/-- One overlap layer grouped by its support; the binomial count of support
    choices supplies the factor choose(n, 2k-j). -/
theorem overlapLayer_le_canonical (n k i : ℕ) :
    (∑ p ∈ overlapLayer n k i, pairProb p.1 p.2) ≤
      (n.choose (2*k-(i+1)):ℝ)*canonicalChainSum (2*k-(i+1)) k / ((2*k-(i+1)).factorial:ℝ) := by
  let d := 2*k-(i+1)
  let g (p : Finset (Fin n) × Finset (Fin n)) := p.1∪p.2
  have hm (p) (hp : p ∈ overlapLayer n k i) : g p ∈ choices n d := by
    apply mem_powersetCard.mpr
    exact ⟨subset_univ _,layer_union_card hp⟩
  change _ ≤ (n.choose d:ℝ)*canonicalChainSum d k / (d.factorial:ℝ)
  calc
    _ = ∑ U ∈ choices n d, ∑ p ∈ (overlapLayer n k i).filter (fun p => g p=U), pairProb p.1 p.2 :=
      (sum_fiberwise_of_maps_to hm (fun p => pairProb p.1 p.2)).symm
    _ ≤ ∑ U ∈ choices n d, ∑ p ∈ supportPairs k U, pairProb p.1 p.2 := by
      apply sum_le_sum
      intro U _
      have hsub : (overlapLayer n k i).filter (fun p => g p=U) ⊆ supportPairs k U := by
        intro p hp
        have h := mem_filter.mp hp
        have hp' := (mem_filter.mp (mem_filter.mp h.1).1).1
        exact mem_filter.mpr ⟨hp',h.2⟩
      exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => pairProb_nonneg' p.1 p.2
    _ ≤ ∑ U ∈ choices n d, canonicalChainSum U.card k / (U.card.factorial:ℝ) :=
      sum_le_sum fun U _ => supportProb_le_canonical U
    _ = _ := by
      have he (U) (hU : U ∈ choices n d) : canonicalChainSum U.card k / (U.card.factorial:ℝ) =
          canonicalChainSum d k / (d.factorial:ℝ) := by rw [(mem_powersetCard.mp hU).2]
      rw [sum_congr rfl he]
      simp [choices,card_powersetCard,nsmul_eq_mul,mul_div_assoc]

/-- All overlapping pairs are partitioned by the positive intersection size. -/
theorem overlapSum_le_groupedCanonical (n k : ℕ) :
    overlapSum n k ≤ ∑ i ∈ range k,
      (n.choose (2*k-(i+1)):ℝ)*canonicalChainSum (2*k-(i+1)) k / ((2*k-(i+1)).factorial:ℝ) := by
  rw [overlapSum_eq_pairSum]
  calc
    _ = ∑ i ∈ range k, ∑ p ∈ overlapLayer n k i, pairProb p.1 p.2 :=
      (sum_fiberwise_of_maps_to (fun p hp => overlapIndex_mem_range hp) (fun p => pairProb p.1 p.2)).symm
    _ ≤ _ := sum_le_sum fun i _ => overlapLayer_le_canonical n k i

/-- Once the remaining canonical-support interlacing estimate is proved,
    the exact grouped bound needed by the analytic pipeline follows. -/
theorem overlapSum_le_groupedInterlace_of_canonical
    (h : ∀ k j : ℕ, 1≤j → j≤k → canonicalChainSum (2*k-j) k ≤ interlaceWeight j (k-j))
    (n k : ℕ) : overlapSum n k ≤ ∑ i ∈ range k,
      (n.choose (2*k-(i+1)):ℝ)*interlaceWeight (i+1) (k-(i+1)) / ((2*k-(i+1)).factorial:ℝ) := by
  apply (overlapSum_le_groupedCanonical n k).trans
  apply sum_le_sum
  intro i hi
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h k (i+1) (by omega) (Nat.lt_iff_add_one_le.mp (mem_range.mp hi))

#print axioms overlapSum_eq_pairSum
#print axioms overlapPair_bounds
#print axioms layer_union_card
#print axioms overlapLayer_le_canonical
#print axioms overlapSum_le_groupedCanonical
#print axioms overlapSum_le_groupedInterlace_of_canonical
end R73
end
