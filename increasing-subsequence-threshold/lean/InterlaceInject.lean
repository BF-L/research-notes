import R73Sort
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace R73Nibelungen
open R73Sort
variable {n : ℕ}

/-- A permutation supported inside a finite set also maps that set into itself. -/
theorem support_maps_to {U : Finset (Fin n)} {r : Ω n}
    (hr : r ∈ permsOfFinset U) {i : Fin n} (hi : i ∈ U) : r i ∈ U := by
  rw [mem_perms_of_finset_iff] at hr
  by_contra h
  have hfix : r (r i) = r i := by
    by_contra hne
    exact h (hr hne)
  have hri : r i = i := r.injective hfix
  exact h (hri.symm ▸ hi)

/-- Sorting a union and then composing by a supported permutation preserves
the increasing-chain tests after passing to relative order. -/
theorem inc_mul_iff {U S : Finset (Fin n)} {q r : Ω n}
    (hS : S ⊆ U) (hq : Inc U q) (hr : r ∈ permsOfFinset U) :
    Inc S (q * r) ↔ Inc S r := by
  constructor
  · intro h i hi j hj hij
    have hri := support_maps_to hr (hS hi)
    have hrj := support_maps_to hr (hS hj)
    have hlt : q (r i) < q (r j) := h hi hj hij
    by_contra hn
    have hle : r j ≤ r i := le_of_not_gt hn
    rcases hle.eq_or_lt with he | he
    · exact (ne_of_lt hlt) (congrArg q he.symm)
    · exact (not_lt_of_ge (hq hrj hri he).le) hlt
  · intro h i hi j hj hij
    exact hq (support_maps_to hr (hS hi))
      (support_maps_to hr (hS hj)) (h hi hj hij)

/-- Strictly monotone restrictions are uniquely specified by the image set. -/
theorem inc_image_eqOn {S : Finset (Fin n)} {p q : Ω n}
    (hp : Inc S p) (hq : Inc S q) (he : S.image p = S.image q) :
    Set.EqOn p q (S : Set (Fin n)) := by
  let I := S.image p
  have hI : I.card = S.card := card_image_of_injective S p.injective
  have unique (r : Ω n) (hr : Inc S r) (hri : S.image r = I) :
      (fun j => r (S.orderEmbOfFin rfl j)) =
      I.orderEmbOfFin hI := by
    apply orderEmbOfFin_unique
    · intro j
      rw [← hri]
      exact mem_image.mpr ⟨S.orderEmbOfFin rfl j, (S.orderIsoOfFin rfl j).property, rfl⟩
    · intro i j hij
      exact hr (S.orderIsoOfFin rfl i).property (S.orderIsoOfFin rfl j).property
        ((S.orderEmbOfFin rfl).strictMono hij)
  have hsorted := (unique p hp rfl).trans (unique q hq he.symm).symm
  intro i hi
  obtain ⟨j,hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨i,hi⟩
  have hj' : S.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
  rw [←hj']
  exact congrFun hsorted j

/-- A common increasing permutation supported on a union is determined by its
two chain images. This gives the injectivity component of interlacing. -/
theorem two_chain_images_injective {S T : Finset (Fin n)} {r r' : Ω n}
    (hr : r ∈ permsOfFinset (S ∪ T)) (hr' : r' ∈ permsOfFinset (S ∪ T))
    (hS : Inc S r) (hT : Inc T r) (hS' : Inc S r') (hT' : Inc T r')
    (eS : S.image r = S.image r') (eT : T.image r = T.image r') :
    r = r' := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ S ∪ T
  · rw [mem_union] at hi
    exact hi.elim (fun hs => inc_image_eqOn hS hS' eS hs)
      (fun ht => inc_image_eqOn hT hT' eT ht)
  · have h1 : r i = i := by
      rw [mem_perms_of_finset_iff] at hr
      by_contra hn
      exact hi (hr hn)
    have h2 : r' i = i := by
      rw [mem_perms_of_finset_iff] at hr'
      by_contra hn
      exact hi (hr' hn)
    exact h1.trans h2.symm

/-- Prefix order statistics on a chain are preserved by its increasing image. -/
theorem prefix_filter_image {S : Finset (Fin n)} {r : Ω n}
    (hr : Inc S r) {x : Fin n} (hx : x ∈ S) :
    (S.filter (fun y => y < x)).image r =
    (S.image r).filter (fun y => y < r x) := by
  ext z
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy.1,rfl⟩,hr hy.1 hx hy.2⟩
  · rintro ⟨⟨y,hy,rfl⟩,hlt⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    by_contra hn
    have hle : x ≤ y := le_of_not_gt hn
    rcases hle.eq_or_lt with he | he
    · exact (ne_of_lt hlt) (congrArg r he.symm)
    · exact (not_lt_of_ge (hr hx hy he).le) hlt

theorem prefix_count_image {S : Finset (Fin n)} {r : Ω n}
    (hr : Inc S r) {x : Fin n} (hx : x ∈ S) :
    ((S.image r).filter (fun y => y < r x)).card =
    (S.filter (fun y => y < x)).card := by
  rw [← prefix_filter_image hr hx, card_image_of_injective _ r.injective]

/-- Both chains have the same common image; gap signatures may therefore be
built by cumulative ranks of common positions. -/
theorem chain_image_inter (S T : Finset (Fin n)) (r : Ω n) :
    S.image r ∩ T.image r = (S ∩ T).image r := by
  ext x
  simp only [mem_inter,mem_image]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,b,hb,he⟩
    have e : b = a := r.injective he
    exact ⟨a,⟨ha,e ▸ hb⟩,rfl⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,⟨a,hb,rfl⟩⟩

theorem common_prefixes_image {S T : Finset (Fin n)} {r : Ω n}
    (hs : Inc S r) (ht : Inc T r) {x : Fin n} (hx : x ∈ S ∩ T) :
    ((S.image r).filter (fun y => y < r x)).card =
      (S.filter (fun y => y < x)).card ∧
    ((T.image r).filter (fun y => y < r x)).card =
      (T.filter (fun y => y < x)).card ∧
    (((S.image r) ∩ (T.image r)).filter (fun y => y < r x)).card =
      ((S ∩ T).filter (fun y => y < x)).card := by
  have hmem := mem_inter.mp hx
  have hst : Inc (S ∩ T) r := by
    intro i hi j hj hij
    exact hs (mem_inter.mp hi).1 (mem_inter.mp hj).1 hij
  refine ⟨prefix_count_image hs hmem.1,prefix_count_image ht hmem.2,?_⟩
  rw [chain_image_inter]
  exact prefix_count_image hst hx

/-- Relative prefix-count equality for any subset of a chain. -/
theorem subset_prefix_filter_image {S W : Finset (Fin n)} {r : Ω n}
    (hw : W ⊆ S) (hr : Inc S r) {x : Fin n} (hx : x ∈ S) :
    (W.filter (fun y => y < x)).image r =
    (W.image r).filter (fun y => y < r x) := by
  ext z
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy.1,rfl⟩,hr (hw hy.1) hx hy.2⟩
  · rintro ⟨⟨y,hy,rfl⟩,hlt⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    by_contra hn
    have hle : x ≤ y := le_of_not_gt hn
    rcases hle.eq_or_lt with he | he
    · exact (ne_of_lt hlt) (congrArg r he.symm)
    · exact (not_lt_of_ge (hr hx (hw hy) he).le) hlt

theorem subset_prefix_count_image {S W : Finset (Fin n)} {r : Ω n}
    (hw : W ⊆ S) (hr : Inc S r) {x : Fin n} (hx : x ∈ S) :
    ((W.image r).filter (fun y => y < r x)).card =
    (W.filter (fun y => y < x)).card := by
  rw [← subset_prefix_filter_image hw hr hx, card_image_of_injective _ r.injective]

/-- A left-chain gap is indexed by the number of common positions preceding
its members; this includes initial and terminal gaps uniformly. -/
def gapMembers (S T : Finset (Fin n)) (i : ℕ) : Finset (Fin n) :=
  (S \ T).filter (fun x => ((S ∩ T).filter (fun y => y < x)).card = i)

theorem chain_image_sdiff (S T : Finset (Fin n)) (r : Ω n) :
    S.image r \ T.image r = (S \ T).image r := by
  ext x
  simp only [mem_sdiff,mem_image]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hb⟩
    exact ⟨a,⟨ha,fun ht => hb ⟨a,ht,rfl⟩⟩,rfl⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro ⟨b,ht,he⟩
    exact hb ((r.injective he) ▸ ht)

/-- Every left gap maps onto the corresponding left gap of the image
chains. Applying with S,T exchanged supplies the right gap. -/
theorem gap_members_image {S T : Finset (Fin n)} {r : Ω n}
    (hs : Inc S r) (i : ℕ) :
    (gapMembers S T i).image r = gapMembers (S.image r) (T.image r) i := by
  unfold gapMembers
  rw [chain_image_sdiff,chain_image_inter]
  ext x
  simp only [mem_image,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨y,⟨hy,ht⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rw [subset_prefix_count_image (W := S ∩ T) (S := S)
      (fun _ hm => (mem_inter.mp hm).1) hs hy.1,ht]
  · rintro ⟨⟨y,hy,rfl⟩,ht⟩
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    rw [subset_prefix_count_image (W := S ∩ T) (S := S)
      (fun _ hm => (mem_inter.mp hm).1) hs hy.1] at ht
    exact ht

/-- The common increasing permutation preserves the two full gap-size
profiles. No assumptions on admissible indices are needed. -/
theorem gap_sizes_preserved {S T : Finset (Fin n)} {r : Ω n}
    (hs : Inc S r) (ht : Inc T r) (i : ℕ) :
    (gapMembers (S.image r) (T.image r) i).card = (gapMembers S T i).card ∧
    (gapMembers (T.image r) (S.image r) i).card = (gapMembers T S i).card := by
  constructor
  · rw [← gap_members_image hs, card_image_of_injective _ r.injective]
  · rw [← gap_members_image ht, card_image_of_injective _ r.injective]

#print axioms support_maps_to
#print axioms inc_mul_iff
#print axioms inc_image_eqOn
#print axioms two_chain_images_injective
#print axioms prefix_filter_image
#print axioms prefix_count_image
#print axioms chain_image_inter
#print axioms common_prefixes_image
#print axioms subset_prefix_filter_image
#print axioms subset_prefix_count_image
#print axioms chain_image_sdiff
#print axioms gap_members_image
#print axioms gap_sizes_preserved
end R73Nibelungen
