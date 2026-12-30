import DisjointProgress
open Finset R73Sort Equiv
open scoped Classical
noncomputable section
namespace R73

/-- A permutation supported on U maps U into itself. -/
lemma supported_perm_mem {n : ℕ} {U : Finset (Fin n)} {r : Ω n}
    (hr : r ∈ permsOfFinset U) {i : Fin n} (hi : i ∈ U) : r i ∈ U := by
  by_contra hout
  have hrfix : r (r i) = r i := by
    by_contra hn
    exact hout (mem_perms_of_finset_iff.mp hr hn)
  have he := r.injective hrfix
  exact hout (he.symm ▸ hi)

/-- Multiplication by a permutation which is sorted on the whole support
preserves and reflects the increasing event on any subchain. -/
lemma inc_sorted_mul_iff {n : ℕ} {U s : Finset (Fin n)} {q r : Ω n}
    (hs : s ⊆ U) (hq : Inc U q) (hr : r ∈ permsOfFinset U) :
    Inc s (q*r) ↔ Inc s r := by
  constructor <;> intro h i hi j hj hij
  · exact (hq.lt_iff_lt (supported_perm_mem hr (hs hi)) (supported_perm_mem hr (hs hj))).mp
      (h hi hj hij)
  · exact hq (supported_perm_mem hr (hs hi)) (supported_perm_mem hr (hs hj)) (h hi hj hij)

/-- Number of support permutations simultaneously increasing on two chains. -/
def chainPermCount {n : ℕ} (s t : Finset (Fin n)) : ℕ :=
    ((permsOfFinset (s∪t)).filter fun r => Inc s r ∧ Inc t r).card

lemma pair_sort_fibre {n : ℕ} (s t : Finset (Fin n)) (q : Ω n) :
    (∑ p : Ω n, if sortAt (s∪t) p = q ∧ Inc s p ∧ Inc t p then (1:ℝ) else 0) =
    (chainPermCount s t:ℝ) * incIndicator (s∪t) q := by
  let U := s∪t
  have hs : s ⊆ U := subset_union_left
  have ht : t ⊆ U := subset_union_right
  rw [sum_boole]
  by_cases hq : Inc U q
  · have he : (univ.filter fun p : Ω n => sortAt U p = q ∧ Inc s p ∧ Inc t p) =
      ((permsOfFinset U).filter fun r => Inc s r ∧ Inc t r).image (fun r => q*r) := by
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hp
        let r := q⁻¹*p
        have hf := (sort_iff U p q).mp hp.1
        have hr : r ∈ permsOfFinset U := by
          rw [mem_perms_of_finset_iff]
          intro i hi
          by_contra hn
          apply hi
          dsimp [r]
          rw [← hf.2 i hn,Perm.inv_apply_self]
        have eq : q*r = p := by simp [r]
        refine ⟨r,⟨hr,?_,?_⟩,eq⟩
        · apply (inc_sorted_mul_iff hs hq hr).mp
          simpa only [eq] using hp.2.1
        · apply (inc_sorted_mul_iff ht hq hr).mp
          simpa only [eq] using hp.2.2
      · rintro ⟨r,⟨hr,hrs,hrt⟩,rfl⟩
        refine ⟨(sort_iff U (q*r) q).mpr ⟨hq,?_⟩,
          (inc_sorted_mul_iff hs hq hr).mpr hrs,(inc_sorted_mul_iff ht hq hr).mpr hrt⟩
        intro i hi
        rw [Perm.mul_apply, show r i = i from by_contra fun ne => hi (mem_perms_of_finset_iff.mp hr ne)]
    change ((univ.filter fun p : Ω n => sortAt U p=q ∧ Inc s p ∧ Inc t p).card:ℝ) = _
    rw [he,card_image_of_injective _ (fun _ _ e => mul_left_cancel e)]
    simp [chainPermCount,incIndicator,U,hq]
  · have he : (univ.filter fun p : Ω n => sortAt U p=q ∧ Inc s p ∧ Inc t p) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro p hp
      exact hq ((sort_iff U p q).mp (mem_filter.mp hp).2.1).1
    change ((univ.filter fun p : Ω n => sortAt U p=q ∧ Inc s p ∧ Inc t p).card:ℝ) = _
    rw [he]
    simp [incIndicator,U,hq]

/-- The exact pair probability equals the supported-chain permutation count
    divided by the support factorial. This is the first counting stage of
    Pinsky Proposition 2, prior to grouping by interlacing signatures. -/
theorem pairProb_eq_chainPermCount {n : ℕ} (s t : Finset (Fin n)) :
    pairProb s t = (chainPermCount s t:ℝ) / ((s∪t).card.factorial:ℝ) := by
  have h : ∑ p : Ω n, incIndicator s p * incIndicator t p =
      (chainPermCount s t:ℝ) * ∑ q : Ω n, incIndicator (s∪t) q := by
    calc
      _ = ∑ p : Ω n, ∑ q : Ω n, if sortAt (s∪t) p=q ∧ Inc s p ∧ Inc t p then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro p _
        by_cases hs : Inc s p <;> by_cases ht : Inc t p <;> simp [incIndicator,hs,ht]
      _ = ∑ q : Ω n, ∑ p : Ω n, if sortAt (s∪t) p=q ∧ Inc s p ∧ Inc t p then (1:ℝ) else 0 := sum_comm
      _ = _ := by simp_rw [pair_sort_fibre,←mul_sum]
  unfold pairProb
  simp only [R73Sort.P,← mul_sum]
  rw [h, mul_left_comm, mul_sum]
  have hh := inc_probability (s∪t)
  simp only [R73Sort.P] at hh
  rw [hh]
  ring

#print axioms supported_perm_mem
#print axioms inc_sorted_mul_iff
#print axioms pair_sort_fibre
#print axioms pairProb_eq_chainPermCount
end R73
end
