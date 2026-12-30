import FiberEncode
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
namespace R73Nibelungen
variable {n : ℕ}

def commonPrefix (C : Finset (Fin n)) (x : Fin n) : ℕ :=
  (C.filter (fun y => y < x)).card

/-- Agreement on all points below x gives identical prefix sets
at every index y≤x. -/
theorem prefix_eq_of_below_agree {C D : Finset (Fin n)} {x y : Fin n}
    (h : ∀ z, z < x → (z ∈ C ↔ z ∈ D)) (hxy : y ≤ x) :
    C.filter (fun z => z < y) = D.filter (fun z => z < y) := by
  ext z
  simp only [mem_filter]
  by_cases hz : z<y
  · simp [hz,h z (lt_of_lt_of_le hz hxy)]
  · simp [hz]

/-- A common point increases the prefix count strictly when passed. -/
theorem prefix_strict_after_mem {C : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ C) (hxy : x < y) :
    commonPrefix C x < commonPrefix C y := by
  unfold commonPrefix
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  constructor
  · intro z hz
    have h := mem_filter.mp hz
    exact mem_filter.mpr ⟨h.1,h.2.trans hxy⟩
  · intro he
    have hmem : x ∈ C.filter (fun z => z < y) := mem_filter.mpr ⟨hx,hxy⟩
    rw [←he] at hmem
    exact (lt_irrefl x) (mem_filter.mp hmem).2

/-- If x belongs to C but not D and all earlier memberships agree,
then the gap immediately preceding x in C is strictly shorter
than the same-index gap in D. -/
theorem first_core_difference_gap_lt {U C D : Finset (Fin n)} {x : Fin n}
    (hxU : x∈U) (hxC : x∈C) (hxD : x∉D)
    (h : ∀ z, z<x → (z∈C ↔ z∈D)) :
    (gapBlock U C (commonPrefix C x)).card <
      (gapBlock U D (commonPrefix C x)).card := by
  have hpref : commonPrefix C x = commonPrefix D x :=
    congrArg Finset.card (prefix_eq_of_below_agree h le_rfl)
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  constructor
  · intro y hy
    have hy' := mem_filter.mp hy
    have hyU := (mem_sdiff.mp hy'.1).1
    have hyC := (mem_sdiff.mp hy'.1).2
    have hcount : commonPrefix C y = commonPrefix C x := hy'.2
    have hyx : y<x := by
      by_contra hn
      have hle : x≤y := le_of_not_gt hn
      rcases hle.eq_or_lt with eq|lt
      · exact hyC (eq ▸ hxC)
      · exact (ne_of_gt (prefix_strict_after_mem hxC lt)) hcount
    have hyD : y∉D := fun hd => hyC ((h y hyx).mpr hd)
    have heq : commonPrefix C y = commonPrefix D y :=
      congrArg Finset.card (prefix_eq_of_below_agree h hyx.le)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyU,hyD⟩,heq.symm.trans hcount⟩
  · intro he
    have hmem : x ∈ gapBlock U D (commonPrefix C x) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxU,hxD⟩,hpref.symm⟩
    rw [← he] at hmem
    exact (mem_sdiff.mp (mem_filter.mp hmem).1).2 hxC

/-- The union and all gap block sizes (indices 0 through the number of
common positions) determine the common set. -/
theorem core_unique_of_block_cards {U C D : Finset (Fin n)} {j : ℕ}
    (hCU : C ⊆ U) (hDU : D ⊆ U) (hc : C.card=j) (hd : D.card=j)
    (hEq : ∀ i : Fin (j+1), (gapBlock U C i.val).card = (gapBlock U D i.val).card) :
    C=D := by
  by_contra hn
  let diff := (C \ D) ∪ (D \ C)
  have hne : diff.Nonempty := by
    by_contra hn'
    apply hn
    ext x
    constructor
    · intro hx
      by_contra hxd
      exact hn' ⟨x,mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,hxd⟩))⟩
    · intro hx
      by_contra hxc
      exact hn' ⟨x,mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx,hxc⟩))⟩
  let x := diff.min' hne
  have hx : x∈diff := min'_mem _ _
  have hagree : ∀ y, y<x → (y∈C ↔ y∈D) := by
    intro y hy
    constructor
    · intro hc'
      by_contra hd'
      have hmem : y∈diff := mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc',hd'⟩))
      exact (not_lt_of_ge (min'_le _ _ hmem)) hy
    · intro hd'
      by_contra hc'
      have hmem : y∈diff := mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hd',hc'⟩))
      exact (not_lt_of_ge (min'_le _ _ hmem)) hy
  rcases mem_union.mp hx with hC|hD
  · have hCD := mem_sdiff.mp hC
    have hlt := first_core_difference_gap_lt (hCU hCD.1) hCD.1 hCD.2 hagree
    have hp : commonPrefix C x ≤ j := by
      unfold commonPrefix
      exact hc ▸ card_filter_le C (fun y => y<x)
    exact (ne_of_lt hlt) (hEq ⟨commonPrefix C x, Nat.lt_succ_of_le hp⟩)
  · have hDC := mem_sdiff.mp hD
    have hlt := first_core_difference_gap_lt (hDU hDC.1) hDC.1 hDC.2
      (fun y hy => (hagree y hy).symm)
    have hp : commonPrefix D x ≤ j := by
      unfold commonPrefix
      exact hd ▸ card_filter_le D (fun y => y<x)
    exact (ne_of_lt hlt) (hEq ⟨commonPrefix D x, Nat.lt_succ_of_le hp⟩).symm

/-- The actual desired fibre: the intersection is not fixed in advance,
only its cardinality and both profiles are given. -/
def SignatureFiber (U : Finset (Fin n)) (j : ℕ) (l m : Fin (j+1) → ℕ) :=
    {p : Finset (Fin n) × Finset (Fin n) //
      p.1 ∪ p.2 = U ∧ (p.1 ∩ p.2).card = j ∧
      ∀ i : Fin (j+1), (gapMembers p.1 p.2 i.val).card=l i ∧
        (gapMembers p.2 p.1 i.val).card=m i}

instance sigFintype (U : Finset (Fin n)) (j : ℕ) (l m : Fin (j+1) → ℕ) :
    Fintype (SignatureFiber U j l m) := by
  classical
  unfold SignatureFiber
  exact Fintype.ofFinite _

theorem signature_core_eq {U : Finset (Fin n)} {j : ℕ} {l m : Fin (j+1) → ℕ}
    (p q : SignatureFiber U j l m) :
    p.val.1 ∩ p.val.2 = q.val.1 ∩ q.val.2 := by
  apply core_unique_of_block_cards (j := j)
  · intro x hx
    have hx' : x ∈ p.val.1 ∪ p.val.2 := mem_union.mpr (Or.inl (mem_inter.mp hx).1)
    exact p.property.1 ▸ hx'
  · intro x hx
    have hx' : x ∈ q.val.1 ∪ q.val.2 := mem_union.mpr (Or.inl (mem_inter.mp hx).1)
    exact q.property.1 ▸ hx'
  · exact p.property.2.1
  · exact q.property.2.1
  · intro i
    have hp := gap_block_card p.val.1 p.val.2 i.val
    have hq := gap_block_card q.val.1 q.val.2 i.val
    simp only [p.property.1,(p.property.2.2 i).1,(p.property.2.2 i).2] at hp
    simp only [q.property.1,(q.property.2.2 i).1,(q.property.2.2 i).2] at hq
    exact hp.trans hq.symm

/-- The full signature fibre is bounded by the product of binomial
coefficients, regardless of which intersection set is present. -/
theorem signature_fiber_card_le (U : Finset (Fin n)) (j : ℕ)
    (l m : Fin (j+1) → ℕ) :
    Fintype.card (SignatureFiber U j l m) ≤ ∏ i, Nat.choose (l i+m i) (l i) := by
  by_cases he : Nonempty (SignatureFiber U j l m)
  · obtain ⟨p⟩ := he
    let C := p.val.1 ∩ p.val.2
    have hc : C.card=j := p.property.2.1
    let f (q : SignatureFiber U j l m) : FixedCoreFiber U C j l m :=
      ⟨q.val,q.property.1,signature_core_eq q p,q.property.2.2⟩
    have hf : Function.Injective f := by
      intro q q' h
      apply Subtype.ext
      exact congrArg (fun x : FixedCoreFiber U C j l m => x.val) h
    exact (Fintype.card_le_of_injective f hf).trans (fixedCore_card_le U C j l m hc)
  · have hz : IsEmpty (SignatureFiber U j l m) := not_nonempty_iff.mp he
    simp [Fintype.card_of_isEmpty]

#print axioms prefix_eq_of_below_agree
#print axioms prefix_strict_after_mem
#print axioms first_core_difference_gap_lt
#print axioms core_unique_of_block_cards
#print axioms signature_core_eq
#print axioms signature_fiber_card_le
end R73Nibelungen
