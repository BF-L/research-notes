import SupportPairProgress
open Finset R73Sort Equiv
open scoped Classical
noncomputable section
namespace R73

/-- Increasing on a chain viewed inside the common support. -/
def localInc {n : ℕ} (U s : Finset (Fin n)) (r : Perm U) : Prop :=
    StrictMonoOn r {x : U | x.val ∈ s}

lemma inc_ofSubtype_iff {n : ℕ} {U s : Finset (Fin n)} (hs : s ⊆ U) (r : Perm U) :
    Inc s (Perm.ofSubtype r) ↔ localInc U s r := by
  constructor
  · intro h a ha b hb hab
    change (r a).val < (r b).val
    simpa using h ha hb hab
  · intro h a ha b hb hab
    rw [Perm.ofSubtype_apply_of_mem r (hs ha),Perm.ofSubtype_apply_of_mem r (hs hb)]
    exact h (show (⟨a,hs ha⟩:U).val ∈ s from ha) (show (⟨b,hs hb⟩:U).val ∈ s from hb) hab

lemma supported_mem_iff {n : ℕ} {U : Finset (Fin n)} {r : Ω n}
    (hr : r ∈ permsOfFinset U) : ∀ i, i ∈ U ↔ r i ∈ U := by
  intro i
  constructor
  · exact supported_perm_mem hr
  · intro hi
    by_contra hn
    have e : r i = i := by
      by_contra he
      exact hn (mem_perms_of_finset_iff.mp hr he)
    exact hn (e ▸ hi)

/-- The two-chain support count computed on the finite subtype itself. -/
theorem chainPermCount_local {n : ℕ} (s t : Finset (Fin n)) :
    chainPermCount s t = ((univ : Finset (Perm ↥(s∪t))).filter fun r =>
      localInc (s∪t) s r ∧ localInc (s∪t) t r).card := by
  let U := s∪t
  have hs : s ⊆ U := subset_union_left
  have ht : t ⊆ U := subset_union_right
  have he : ((permsOfFinset U).filter fun r => Inc s r ∧ Inc t r) =
      ((univ : Finset (Perm U)).filter fun r => localInc U s r ∧ localInc U t r).image
      (fun r => Perm.ofSubtype r) := by
    ext p
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · intro h
      let q := p.subtypePerm (supported_mem_iff h.1)
      have eq : Perm.ofSubtype q = p :=
        Perm.ofSubtype_subtypePerm (supported_mem_iff h.1) (fun _ => mem_perms_of_finset_iff.mp h.1)
      refine ⟨q,⟨?_,?_⟩,eq⟩
      · apply (inc_ofSubtype_iff hs q).mp; rw [eq]; exact h.2.1
      · apply (inc_ofSubtype_iff ht q).mp; rw [eq]; exact h.2.2
    · rintro ⟨q,hq,rfl⟩
      refine ⟨?_,(inc_ofSubtype_iff hs q).mpr hq.1,(inc_ofSubtype_iff ht q).mpr hq.2⟩
      rw [mem_perms_of_finset_iff]
      intro a ha
      by_cases ho : a ∈ U
      · exact ho
      · exact False.elim (ha (Perm.ofSubtype_apply_of_not_mem q ho))
  unfold chainPermCount
  change ((permsOfFinset U).filter _).card = _
  rw [he, card_image_of_injective _ Perm.ofSubtype_injective]

#print axioms inc_ofSubtype_iff
#print axioms supported_mem_iff
#print axioms chainPermCount_local
end R73
end
