import StandardSupportProgress
import OverlapProgress
open Finset R73Sort
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
namespace R73

def pairChoices (n k : ℕ) := (choices n k).product (choices n k)
def supportPairs {n : ℕ} (k : ℕ) (U : Finset (Fin n)) :=
  (pairChoices n k).filter fun p => p.1 ∪ p.2 = U

def canonicalPairs (d k : ℕ) := supportPairs k (univ : Finset (Fin d))
def canonicalChainSum (d k : ℕ) : ℝ :=
  ∑ p ∈ canonicalPairs d k, (standardPairCount p.1 p.2:ℝ)

lemma standardChain_image {n : ℕ} {U s : Finset (Fin n)} (hs : s ⊆ U) :
    (standardChain U s).image (fun i => (U.orderIsoOfFin rfl i).val) = s := by
  let e := U.orderIsoOfFin rfl
  ext x
  simp only [mem_image, mem_standardChain]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact hi
  · intro hx
    refine ⟨e.symm ⟨x, hs hx⟩,?_,?_⟩
    · simpa only [e,OrderIso.apply_symm_apply] using hx
    · simp [e]

lemma standardChain_injective_of_subset {n : ℕ} {U s t : Finset (Fin n)}
    (hs : s ⊆ U) (ht : t ⊆ U) (h : standardChain U s = standardChain U t) : s=t := by
  have e := congrArg (fun x : Finset (Fin U.card) => x.image (fun i => (U.orderIsoOfFin rfl i).val)) h
  change (standardChain U s).image (fun i => (U.orderIsoOfFin rfl i).val) =
    (standardChain U t).image (fun i => (U.orderIsoOfFin rfl i).val) at e
  rwa [standardChain_image hs, standardChain_image ht] at e

lemma mem_supportPairs {n k : ℕ} {U : Finset (Fin n)} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ supportPairs k U ↔ p.1.card = k ∧ p.2.card = k ∧ p.1 ∪ p.2 = U := by
  simp [supportPairs,pairChoices,choices,mem_powersetCard,and_assoc]

/-- The total two-chain support count on any fixed set is bounded by the
    canonical-support count. The standardization is injective on pairs. -/
theorem supportCount_le_canonical {n k : ℕ} (U : Finset (Fin n)) :
    (∑ p ∈ supportPairs k U, (chainPermCount p.1 p.2:ℝ)) ≤ canonicalChainSum U.card k := by
  let e (p : Finset (Fin n) × Finset (Fin n)) := (standardChain U p.1,standardChain U p.2)
  have he (p) (hp : p ∈ supportPairs k U) : p.1 ⊆ U ∧ p.2 ⊆ U := by
    have h := (mem_supportPairs.mp hp).2.2
    rw [←h]
    exact ⟨subset_union_left,subset_union_right⟩
  have hinj : Set.InjOn e (↑(supportPairs k U)) := by
    intro p hp q hq h
    exact Prod.ext (standardChain_injective_of_subset (he p hp).1 (he q hq).1 (congrArg Prod.fst h))
      (standardChain_injective_of_subset (he p hp).2 (he q hq).2 (congrArg Prod.snd h))
  have hsub : (supportPairs k U).image e ⊆ canonicalPairs U.card k := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have h := mem_supportPairs.mp hp
    apply mem_supportPairs.mpr
    change (standardChain U p.1).card = k ∧ (standardChain U p.2).card = k ∧
      standardChain U p.1 ∪ standardChain U p.2 = univ
    rw [standardChain_card (he p hp).1, standardChain_card (he p hp).2, ← standardChain_union,h.2.2,standardChain_self]
    exact ⟨h.1,h.2.1,rfl⟩
  unfold canonicalChainSum
  calc
    _ = ∑ p ∈ supportPairs k U, (standardPairCount (e p).1 (e p).2:ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [chainPermCount_standard,(mem_supportPairs.mp hp).2.2]
    _ = ∑ q ∈ (supportPairs k U).image e, (standardPairCount q.1 q.2:ℝ) := (sum_image (f := fun q : Finset (Fin U.card) × Finset (Fin U.card) => (standardPairCount q.1 q.2:ℝ)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- Summing pair probabilities over each fixed support costs only its
    cardinal factorial. -/
theorem supportProb_le_canonical {n k : ℕ} (U : Finset (Fin n)) :
    (∑ p ∈ supportPairs k U, pairProb p.1 p.2) ≤ canonicalChainSum U.card k / (U.card.factorial:ℝ) := by
  have hp (p) (h : p ∈ supportPairs k U) : pairProb p.1 p.2 =
      (chainPermCount p.1 p.2:ℝ)/(U.card.factorial:ℝ) := by
    rw [pairProb_eq_chainPermCount,(mem_supportPairs.mp h).2.2]
  calc
    _ = ∑ p ∈ supportPairs k U, (chainPermCount p.1 p.2:ℝ)/(U.card.factorial:ℝ) := sum_congr rfl hp
    _ = (∑ p ∈ supportPairs k U, (chainPermCount p.1 p.2:ℝ)) / (U.card.factorial:ℝ) := by
      simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (supportCount_le_canonical U) (by positivity)

#print axioms standardChain_image
#print axioms standardChain_injective_of_subset
#print axioms mem_supportPairs
#print axioms supportCount_le_canonical
#print axioms supportProb_le_canonical
end R73
end
