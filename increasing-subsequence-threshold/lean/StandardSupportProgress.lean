import LocalSupportProgress
open Finset R73Sort Equiv
open scoped Classical
noncomputable section
namespace R73

/-- The ordered copy of a chain in the standard support Fin |U|. -/
def standardChain {n : ℕ} (U s : Finset (Fin n)) : Finset (Fin U.card) :=
    univ.filter fun i => (U.orderIsoOfFin rfl i).val ∈ s

lemma mem_standardChain {n : ℕ} (U s : Finset (Fin n)) (i : Fin U.card) :
    i ∈ standardChain U s ↔ (U.orderIsoOfFin rfl i).val ∈ s := by simp [standardChain]

theorem standardChain_card {n : ℕ} {U s : Finset (Fin n)} (hs : s ⊆ U) :
    (standardChain U s).card = s.card := by
  let e := U.orderIsoOfFin rfl
  have he : (standardChain U s).image (fun i => (e i).val) = s := by
    ext x
    simp only [mem_image, mem_standardChain]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro hx
      refine ⟨e.symm ⟨x, hs hx⟩,?_,?_⟩
      · simpa only [e,OrderIso.apply_symm_apply] using hx
      · simp [e]
  conv_rhs => rw [← he]
  rw [card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))]

theorem standardChain_union {n : ℕ} (U s t : Finset (Fin n)) :
    standardChain U (s∪t) = standardChain U s ∪ standardChain U t := by
  ext i
  simp [standardChain]

theorem standardChain_inter {n : ℕ} (U s t : Finset (Fin n)) :
    standardChain U (s∩t) = standardChain U s ∩ standardChain U t := by
  ext i
  simp [standardChain]

theorem standardChain_self {n : ℕ} (U : Finset (Fin n)) : standardChain U U = univ := by
  ext i
  simp [standardChain]

/-- Order transport preserves each increasing-event constraint. -/
lemma localInc_standard_iff {n : ℕ} {U s : Finset (Fin n)} (r : Perm U) :
    localInc U s r ↔ Inc (standardChain U s) ((U.orderIsoOfFin rfl).symm.toEquiv.permCongr r) := by
  let e := U.orderIsoOfFin rfl
  constructor
  · intro h a ha b hb hab
    change e.symm (r (e a)) < e.symm (r (e b))
    apply e.symm.strictMono
    exact h ((mem_standardChain U s a).mp ha) ((mem_standardChain U s b).mp hb) (e.strictMono hab)
  · intro h a ha b hb hab
    have ha' : e.symm a ∈ standardChain U s := by
      rw [mem_standardChain]
      simpa only [e,OrderIso.apply_symm_apply] using ha
    have hb' : e.symm b ∈ standardChain U s := by
      rw [mem_standardChain]
      simpa only [e,OrderIso.apply_symm_apply] using hb
    have hh := h ha' hb' (e.symm.strictMono hab)
    change e.symm (r (e (e.symm a))) < e.symm (r (e (e.symm b))) at hh
    simp only [OrderIso.apply_symm_apply] at hh
    exact e.symm.lt_iff_lt.mp hh

def standardPairCount {d : ℕ} (s t : Finset (Fin d)) : ℕ :=
    ((univ : Finset (Ω d)).filter fun r => Inc s r ∧ Inc t r).card

/-- Canonical support count, independent of where its positions are located. -/
theorem chainPermCount_standard {n : ℕ} (s t : Finset (Fin n)) :
    chainPermCount s t = standardPairCount (standardChain (s∪t) s) (standardChain (s∪t) t) := by
  rw [chainPermCount_local]
  let U := s∪t
  let e := (U.orderIsoOfFin rfl).symm.toEquiv.permCongr
  have he : ((univ : Finset (Perm U)).filter fun r => localInc U s r ∧ localInc U t r).image e =
      ((univ : Finset (Ω U.card)).filter fun r => Inc (standardChain U s) r ∧ Inc (standardChain U t) r) := by
    ext q
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨r,⟨hs,ht⟩,rfl⟩
      exact ⟨(localInc_standard_iff r).mp hs,(localInc_standard_iff r).mp ht⟩
    · intro h
      refine ⟨e.symm q,⟨?_,?_⟩,e.apply_symm_apply q⟩
      · apply (localInc_standard_iff (e.symm q)).mpr
        change Inc (standardChain U s) (e (e.symm q))
        simpa only [Equiv.apply_symm_apply] using h.1
      · apply (localInc_standard_iff (e.symm q)).mpr
        change Inc (standardChain U t) (e (e.symm q))
        simpa only [Equiv.apply_symm_apply] using h.2
  change ((univ : Finset (Perm U)).filter _).card = standardPairCount (standardChain U s) (standardChain U t)
  unfold standardPairCount
  rw [← he,card_image_of_injective _ e.injective]

#print axioms standardChain_card
#print axioms standardChain_union
#print axioms standardChain_inter
#print axioms standardChain_self
#print axioms localInc_standard_iff
#print axioms chainPermCount_standard
end R73
end
