import MomentProgress
open Filter Finset R73Sort
open scoped Topology Classical
noncomputable section
namespace R73

/-- Sorting a disjoint set leaves the second indicator unchanged. -/
lemma indicator_sort_disjoint {n : ℕ} {s t : Finset (Fin n)} (hd : Disjoint s t)
    (p : Ω n) : incIndicator t (sortAt s p) = incIndicator t p := by
  have hf : ∀ i ∈ t, sortAt s p i = p i := by
    intro i hi
    exact ((sort_iff s p (sortAt s p)).mp rfl).2 i
      (fun hs => Finset.disjoint_left.mp hd hs hi)
  have hi : Inc t (sortAt s p) ↔ Inc t p := by
    constructor <;> intro h i hi j hj hij
    · have g := h hi hj hij
      rw [hf i hi, hf j hj] at g
      exact g
    · rw [hf i hi, hf j hj]
      exact h hi hj hij
  simp only [incIndicator, hi]

/-- Pinsky's (3.2), exact independence of two disjoint position subsets. -/
theorem pairProb_disjoint {n : ℕ} {s t : Finset (Fin n)} (hd : Disjoint s t) :
    pairProb s t = (1/(s.card.factorial:ℝ)) * (1/(t.card.factorial:ℝ)) := by
  have fibre (q : Ω n) : ∑ p : Ω n, (if sortAt s p = q then (1:ℝ) else 0) =
      (s.card.factorial:ℝ) * incIndicator s q := by
    rw [R73Sort.fiber]
    unfold incIndicator
    split <;> simp
  have h : (∑ q : Ω n, (∑ p : Ω n, if sortAt s p = q then (1:ℝ) else 0) *
      incIndicator t q) = ∑ p : Ω n, incIndicator t p := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp [ite_mul, indicator_sort_disjoint hd p]
  simp_rw [fibre, mul_assoc, ← mul_sum] at h
  have h' : (s.card.factorial:ℝ) * pairProb s t = ∑ p : Ω n, P p * incIndicator t p := by
    unfold pairProb P
    simp only [← mul_sum]
    linarith only [congrArg (fun x : ℝ => (1/(n.factorial:ℝ))*x) h]
  rw [inc_probability] at h'
  have hs : (s.card.factorial:ℝ) ≠ 0 := by positivity
  rw [show (1/(s.card.factorial:ℝ)) * (1/(t.card.factorial:ℝ)) =
    (1/(t.card.factorial:ℝ)) / s.card.factorial by ring]
  apply (eq_div_iff hs).mpr
  rw [mul_comm, h']

#print axioms indicator_sort_disjoint
#print axioms pairProb_disjoint
end R73
end
