import R079Bridge
noncomputable section
namespace R079
open Finset

/-- C6 graph connectivity in its standard cut formulation. Vertex and edge labels both live
in Fin 6; edge i joins i to i+1 modulo 6. A true edge-state means closed. -/
def ConnectedCut (s : State) : Prop :=
  ∀ v : State, (∃ i, v i = true) → (∃ j, v j = false) →
    ∃ i : Edge, s i = false ∧ v i ≠ v (i+1)
def CountClosed (s : State) : ℕ :=
  (s 0).toNat+(s 1).toNat+(s 2).toNat+(s 3).toNat+(s 4).toNat+(s 5).toNat
def closedSet (s : State) : Finset Edge := Finset.univ.filter (fun i => s i = true)
lemma count_card : ∀ s : State, CountClosed s = (closedSet s).card := by
  unfold CountClosed closedSet
  decide +kernel

-- This enumerates just the vertex cuts, not pairs of edge-states and vertex cuts.
lemma cutTwice : ∀ v : State, (∃ i, v i = true) → (∃ j, v j = false) →
    ∃ i j : Edge, i ≠ j ∧ v i ≠ v (i+1) ∧ v j ≠ v (j+1) := by
  decide +kernel
def between (i j k : Edge) : Bool := decide (min i.val j.val < k.val ∧ k.val ≤ max i.val j.val)
lemma between_nontrivial : ∀ i j : Edge, i ≠ j →
    (∃ k, between i j k = true) ∧ (∃ k, between i j k = false) := by
  unfold between
  decide +kernel
lemma between_cross : ∀ i j k : Edge, i ≠ j → between i j k ≠ between i j (k+1) → k=i ∨ k=j := by
  unfold between
  decide +kernel
lemma connected_iff (s : State) : ConnectedCut s ↔ CountClosed s ≤ 1 := by
  rw [count_card]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hnot)
    have hi' : s i = true := (Finset.mem_filter.mp hi).2
    have hj' : s j = true := (Finset.mem_filter.mp hj).2
    obtain ⟨ht,hf⟩ := between_nontrivial i j hij
    obtain ⟨k,hk,hcross⟩ := h (between i j) ht hf
    rcases between_cross i j k hij hcross with rfl | rfl <;> simp_all
  · intro h v ht hf
    obtain ⟨i,j,hij,hi,hj⟩ := cutTwice v ht hf
    by_cases hs : s i = true
    · have hj' : s j = false := by
        cases hh : s j
        · rfl
        · have hc : i=j := Finset.card_le_one.mp h i (by simp [closedSet,hs]) j (by simp [closedSet,hh])
          contradiction
      exact ⟨j,hj',hj⟩
    · have hi' : s i = false := by cases hh : s i <;> simp_all
      exact ⟨i,hi',hi⟩
def connIndicator (s : State) : ℝ := by classical exact if ConnectedCut s then 1 else 0
lemma indicator_eq : connIndicator = F := by
  classical
  funext s
  unfold connIndicator F FZ
  rw [connected_iff]
  unfold CountClosed
  split <;> norm_num
theorem tableGraphInterval (h : LegalTable μ (1-p)) (hp : 3/4 ≤ p) (hp' : p ≤ 19/25) :
    ET μ connIndicator ≥ 691/2000+34/25*(p-3/4)+7/100000 := by
  rw [indicator_eq]
  exact tableInterval h hp hp'
#print axioms connected_iff
#print axioms tableGraphInterval

/-- The achievable connection probabilities in the original cut model. -/
def graphValues (p : ℝ) : Set ℝ := {w | ∃ μ : State → ℝ, LegalTable μ (1-p) ∧ ET μ connIndicator = w}
lemma graphValues_eq (p : ℝ) : graphValues p = values p := by
  simp only [graphValues,indicator_eq,values]
/-- Strict lower bound for the infimum of all connection probabilities on C6. -/
theorem graphInfimumStrict (hp : 3/4 ≤ p) (hp' : p ≤ 19/25) :
    sInf (graphValues p) > 691/2000+34/25*(p-3/4) := by
  rw [graphValues_eq]
  exact infimumStrict hp hp'
theorem graphAtThreeQuarters : sInf (graphValues (3/4)) > 691/2000 := by
  linarith [graphInfimumStrict (p := 3/4) (by norm_num) (by norm_num)]
#print axioms graphInfimumStrict
#print axioms graphAtThreeQuarters

end R079
end
