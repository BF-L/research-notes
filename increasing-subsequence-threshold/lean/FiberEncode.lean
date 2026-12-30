import InterlaceInject
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
namespace R73Nibelungen
variable {n : ℕ}

/-- The admissible non-common positions in gap i. -/
def gapBlock (U C : Finset (Fin n)) (i : ℕ) : Finset (Fin n) :=
  (U \ C).filter (fun x => (C.filter (fun y => y < x)).card = i)

theorem gap_mem_subset_block (S T : Finset (Fin n)) (i : ℕ) :
    gapMembers S T i ⊆ gapBlock (S ∪ T) (S ∩ T) i := by
  intro x hx
  simp only [gapMembers, gapBlock, mem_filter,mem_sdiff,mem_union,mem_inter] at hx ⊢
  exact ⟨⟨Or.inl hx.1.1, fun h => hx.1.2 h.2⟩,hx.2⟩

theorem gap_union_block (S T : Finset (Fin n)) (i : ℕ) :
    gapMembers S T i ∪ gapMembers T S i = gapBlock (S ∪ T) (S ∩ T) i := by
  ext x
  simp only [gapMembers,gapBlock, inter_comm T S,mem_filter,mem_union,mem_sdiff,mem_inter]
  tauto

theorem gaps_disjoint (S T : Finset (Fin n)) (i : ℕ) :
    Disjoint (gapMembers S T i) (gapMembers T S i) := by
  rw [disjoint_left]
  intro x h1 h2
  simp only [gapMembers,mem_filter,mem_sdiff] at h1 h2
  exact h1.1.2 h2.1.1

theorem gap_block_card (S T : Finset (Fin n)) (i : ℕ) :
    (gapBlock (S ∪ T) (S ∩ T) i).card =
      (gapMembers S T i).card + (gapMembers T S i).card := by
  rw [← gap_union_block,card_union_of_disjoint (gaps_disjoint S T i)]

def FixedCoreFiber (U C : Finset (Fin n)) (j : ℕ) (l m : Fin (j+1) → ℕ) :=
    {p : Finset (Fin n) × Finset (Fin n) //
      p.1 ∪ p.2 = U ∧ p.1 ∩ p.2 = C ∧
      ∀ i : Fin (j+1), (gapMembers p.1 p.2 i.val).card=l i ∧
        (gapMembers p.2 p.1 i.val).card=m i}

instance fixedCoreFintype (U C : Finset (Fin n)) (j : ℕ) (l m : Fin (j+1) → ℕ) :
    Fintype (FixedCoreFiber U C j l m) := by
  classical
  unfold FixedCoreFiber
  exact Fintype.ofFinite _

/-- In fixed support and common core, record only each left gap subset.
    The right chain is recoverable as the complement outside the core. -/
def fixedCoreEncode (U C : Finset (Fin n)) (j : ℕ) (l m : Fin (j+1) → ℕ)
    (p : FixedCoreFiber U C j l m) (i : Fin (j+1)) :
    ↥((gapBlock U C i.val).powersetCard (l i)) :=
  ⟨gapMembers p.val.1 p.val.2 i.val, by
    rw [mem_powersetCard]
    constructor
    · simpa only [p.property.1,p.property.2.1] using
        gap_mem_subset_block p.val.1 p.val.2 i.val
    · exact (p.property.2.2 i).1⟩

theorem fixedCoreEncode_injective (U C : Finset (Fin n)) (j : ℕ)
    (l m : Fin (j+1) → ℕ) (hc : C.card=j) :
    Function.Injective (fixedCoreEncode U C j l m) := by
  intro p q epq
  have eGap (i : Fin (j+1)) :
      gapMembers p.val.1 p.val.2 i.val = gapMembers q.val.1 q.val.2 i.val :=
    congrArg Subtype.val (congrFun epq i)
  have eL : p.val.1 = q.val.1 := by
    ext x
    have core_imp {P : FixedCoreFiber U C j l m} (h : x∈C) : x∈P.val.1 := by
      rw [←P.property.2.1] at h
      exact (mem_inter.mp h).1
    by_cases hC : x∈C
    · exact iff_of_true (core_imp (P := p) hC) (core_imp (P := q) hC)
    · let i : Fin (j+1) := ⟨(C.filter (fun y => y < x)).card, by
        have hl := card_filter_le (s := C) (p := fun y : Fin n => y < x)
        omega⟩
      have equiv_mem (P : FixedCoreFiber U C j l m) :
          x∈P.val.1 ↔ x∈gapMembers P.val.1 P.val.2 i.val := by
        constructor
        · intro hx
          unfold gapMembers
          apply mem_filter.mpr
          refine ⟨mem_sdiff.mpr ⟨hx,?_⟩,?_⟩
          · intro ht
            exact hC (P.property.2.1 ▸ mem_inter.mpr ⟨hx,ht⟩)
          · rw [P.property.2.1]
        · intro hx
          exact (mem_sdiff.mp (mem_filter.mp hx).1).1
      calc
        x ∈ p.val.1 ↔ x ∈ gapMembers p.val.1 p.val.2 i.val := equiv_mem p
        _ ↔ x ∈ gapMembers q.val.1 q.val.2 i.val := by rw [eGap i]
        _ ↔ x ∈ q.val.1 := (equiv_mem q).symm
  have eR : p.val.2 = q.val.2 := by
    ext x
    have char (P : FixedCoreFiber U C j l m) :
        x∈P.val.2 ↔ x∈C ∨ (x∈U ∧ x∉P.val.1) := by
      have hU := congrArg (fun s : Finset (Fin n) => x∈s) P.property.1
      have hC := congrArg (fun s : Finset (Fin n) => x∈s) P.property.2.1
      simp only [mem_union,mem_inter] at hU hC
      tauto
    exact (char p).trans (by rw [eL]; exact (char q).symm)
  exact Subtype.ext (Prod.ext eL eR)

/-- Cardinality upper bound for a given common core and two gap profiles.
    The nonempty fibre itself certifies the gap-block sizes. -/
theorem fixedCore_card_le (U C : Finset (Fin n)) (j : ℕ)
    (l m : Fin (j+1) → ℕ) (hc : C.card=j) :
    Fintype.card (FixedCoreFiber U C j l m) ≤ ∏ i, Nat.choose (l i+m i) (l i) := by
  by_cases he : Nonempty (FixedCoreFiber U C j l m)
  · obtain ⟨p⟩ := he
    have hBlock (i : Fin (j+1)) : (gapBlock U C i.val).card = l i + m i := by
      have h := gap_block_card p.val.1 p.val.2 i.val
      simpa only [p.property.1,p.property.2.1,(p.property.2.2 i).1,(p.property.2.2 i).2] using h
    calc
      _ ≤ Fintype.card (∀ i : Fin (j+1), ↥((gapBlock U C i.val).powersetCard (l i))) :=
        Fintype.card_le_of_injective _ (fixedCoreEncode_injective U C j l m hc)
      _ = _ := by
        rw [Fintype.card_pi]
        apply prod_congr rfl
        intro i _
        rw [Fintype.card_coe,card_powersetCard,hBlock]
  · have hz : IsEmpty (FixedCoreFiber U C j l m) := not_nonempty_iff.mp he
    simp [Fintype.card_of_isEmpty]

#print axioms gap_mem_subset_block
#print axioms gap_union_block
#print axioms gap_block_card
#print axioms fixedCoreEncode_injective
#print axioms fixedCore_card_le
end R73Nibelungen
