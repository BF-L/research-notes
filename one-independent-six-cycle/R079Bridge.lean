import R079
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic
noncomputable section
namespace R079
open Finset

/-- Standard probability-table model: an unrestricted real weight for each binary six-edge state. -/
def ET (μ : State → ℝ) (f : State → ℝ) : ℝ := ∑ s, μ s * f s
def tableLaw (μ : State → ℝ) : Law := (Finset.univ : Finset State).toList.map (fun s => (μ s,s))
lemma E_table (μ : State → ℝ) (f : State → ℝ) : E (tableLaw μ) f = ET μ f := by
  simp [tableLaw,ET,E,List.map_map,Function.comp_def]
lemma table_pos (μ : State → ℝ) (h : ∀ s, 0 ≤ μ s) : ∀ p ∈ tableLaw μ, 0 ≤ p.1 := by
  intro p hp
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  exact h s

/-- The independence hypothesis requires factorization for all joint binary patterns. -/
def event (B : Finset Edge) (pattern : State) (s : State) : ℝ := by
  classical
  exact if ∀ i ∈ B, s i = pattern i then 1 else 0
def VectorIndependent (μ : State → ℝ) : Prop :=
  ∀ B C : Finset Edge, disj B C → ∀ pattern : State,
    ET μ (event (B ∪ C) pattern) = ET μ (event B pattern) * ET μ (event C pattern)
lemma moment_event (B : Finset Edge) : event B (fun _ => true) = M B := by
  classical
  funext s
  induction B using Finset.induction_on with
  | empty => simp [event,M]
  | insert i B hi ih =>
    unfold event M at *
    rw [Finset.prod_insert hi]
    by_cases hB : ∀ j ∈ B, s j = true <;> cases hsi : s i <;>
      simp [Finset.forall_mem_insert,hsi,hB,X] at ih ⊢ <;> try exact ih
structure LegalTable (μ : State → ℝ) (q : ℝ) : Prop where
  pos : ∀ s, 0 ≤ μ s
  mass : ET μ (fun _ => 1) = 1
  marginal : ∀ i, ET μ (X i) ≤ q
  independent : VectorIndependent μ
lemma legalTable_to_legal (h : LegalTable μ q) : Legal (tableLaw μ) q := by
  refine ⟨table_pos μ h.pos,?_,?_,?_⟩
  · rw [E_table]; exact h.mass
  · intro i; rw [E_table]; exact h.marginal i
  · intro B C hd
    simp only [E_table]
    have hi := h.independent B C hd (fun _ => true)
    simpa only [moment_event] using hi

/-- The graph C6 remains connected iff at most one of its edges is closed.
The theorem now proves the finite probability-table statement for that event. -/
theorem tableInterval (h : LegalTable μ (1-p)) (hp : 3/4 ≤ p) (hp' : p ≤ 19/25) :
    ET μ F ≥ 691/2000+34/25*(p-3/4)+7/100000 := by
  rw [← E_table]
  have h' : Legal (tableLaw μ) (1/4-(p-3/4)) := by
    convert legalTable_to_legal h using 1 <;> ring
  exact uniformLowerBound h' (by linarith) (by linarith)
theorem tableIntervalStrict (h : LegalTable μ (1-p)) (hp : 3/4 ≤ p) (hp' : p ≤ 19/25) :
    ET μ F > 691/2000+34/25*(p-3/4) := by
  linarith [tableInterval h hp hp']
theorem tableAtThreeQuarters (h : LegalTable μ (1-3/4)) : ET μ F > 691/2000 := by
  simpa using tableIntervalStrict h (by norm_num) (by norm_num)

def values (p : ℝ) : Set ℝ := {w | ∃ μ : State → ℝ, LegalTable μ (1-p) ∧ ET μ F = w}
lemma values_lower (hp : 3/4 ≤ p) (hp' : p ≤ 19/25) :
    ∀ w ∈ values p, 691/2000+34/25*(p-3/4)+7/100000 ≤ w := by
  rintro w ⟨μ,h,rfl⟩
  exact tableInterval h hp hp'
lemma values_nonempty (hp : p ≤ 1) : (values p).Nonempty := by
  classical
  let s0 : State := fun _ => false
  let μ : State → ℝ := fun s => if s=s0 then 1 else 0
  have hEt (f : State → ℝ) : ET μ f = f s0 := by simp [ET,μ,ite_mul]
  refine ⟨ET μ F,μ,⟨?_,?_,?_,?_⟩,rfl⟩
  · intro s; dsimp [μ]; split <;> norm_num
  · rw [hEt]
  · intro i; rw [hEt]; simp [X,s0]; linarith
  · intro B C hd pat
    simp only [hEt,event,Finset.forall_mem_union]
    by_cases hb : ∀ i ∈ B, s0 i = pat i
    · by_cases hc : ∀ i ∈ C, s0 i = pat i
      · simp only [if_pos (And.intro hb hc), if_pos hb, if_pos hc, mul_one]
      · have hbc : ¬ ((∀ i ∈ B, s0 i = pat i) ∧ (∀ i ∈ C, s0 i = pat i)) := fun h => hc h.2
        simp only [if_neg hbc, if_pos hb, if_neg hc, mul_zero]
    · by_cases hc : ∀ i ∈ C, s0 i = pat i
      · have hbc : ¬ ((∀ i ∈ B, s0 i = pat i) ∧ (∀ i ∈ C, s0 i = pat i)) := fun h => hb h.1
        simp only [if_neg hbc, if_neg hb, if_pos hc, zero_mul]
      · have hbc : ¬ ((∀ i ∈ B, s0 i = pat i) ∧ (∀ i ∈ C, s0 i = pat i)) := fun h => hb h.1
        simp only [if_neg hbc, if_neg hb, if_neg hc, zero_mul]
theorem infimumStrict (hp : 3/4 ≤ p) (hp' : p ≤ 19/25) :
    sInf (values p) > 691/2000+34/25*(p-3/4) := by
  have h := le_csInf (values_nonempty (by linarith : p ≤ 1)) (values_lower hp hp')
  linarith
#print axioms tableInterval
#print axioms tableAtThreeQuarters
#print axioms infimumStrict

end R079
end

