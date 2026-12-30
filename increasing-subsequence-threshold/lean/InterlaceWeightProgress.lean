import LargestGapProgress
open Finset
open scoped Classical
noncomputable section
namespace R73

/-- The interlacing sum in Pinsky Proposition 2, represented by bounded
    finite tuples of the two gap lengths. -/
def interlaceWeight (j N : ℕ) : ℝ :=
  ∑ p : (Fin (j+1) → Fin (N+1)) × (Fin (j+1) → Fin (N+1)),
    if (∑ i,(p.1 i:ℕ))=N ∧ (∑ i,(p.2 i:ℕ))=N then
      ∏ i, (((p.1 i:ℕ)+(p.2 i:ℕ)).choose (p.1 i:ℕ):ℝ)^2 else 0

/-- Sum over the combined gap sizes and possible left-chain assignments. -/
def profileWeight (j N : ℕ) : ℝ :=
  ∑ t : Fin (j+1) → Fin (2*N+1), if (∑ i,(t i:ℕ))=2*N then
    gapWeight j (2*N) N (fun i => (t i:ℕ)) else 0

def centralProfiles (j M : ℕ) : ℝ :=
  ∑ t : Fin (j+1) → Fin (M+1), if (∑ i,(t i:ℕ))=M then
    ∏ i, centralRatio (t i:ℕ) else 0

/-- Combining the two gap tuples gives an injective description in terms of
    combined sizes and left-chain lengths. The upper bound is sufficient. -/
theorem interlaceWeight_le_profile (j N : ℕ) :
    interlaceWeight j N ≤ profileWeight j N := by
  let Src := (Fin (j+1) → Fin (N+1)) × (Fin (j+1) → Fin (N+1))
  let Dst := (Fin (j+1) → Fin (2*N+1)) × (Fin (j+1) → Fin (2*N+1))
  let e (p : Src) : Dst :=
    (fun i => ⟨(p.1 i:ℕ)+(p.2 i:ℕ), by have h1 := (p.1 i).isLt; have h2 := (p.2 i).isLt; omega⟩,
     fun i => ⟨(p.1 i:ℕ), by have h1 := (p.1 i).isLt; omega⟩)
  let a (p : Src) : ℝ := if (∑ i,(p.1 i:ℕ))=N ∧ (∑ i,(p.2 i:ℕ))=N then
      ∏ i, (((p.1 i:ℕ)+(p.2 i:ℕ)).choose (p.1 i:ℕ):ℝ)^2 else 0
  let b (q : Dst) : ℝ := if (∑ i,(q.1 i:ℕ))=2*N ∧ (∑ i,(q.2 i:ℕ))=N then
      ∏ i, ((q.1 i:ℕ).choose (q.2 i:ℕ):ℝ)^2 else 0
  have hbn : ∀ q, 0 ≤ b q := by
    intro q
    unfold b
    split_ifs <;> positivity
  have he : Function.Injective e := by
    intro p q h
    have hl (i : Fin (j+1)) : (p.1 i:ℕ) = (q.1 i:ℕ) :=
      congrArg (fun x : Dst => (x.2 i:ℕ)) h
    have ht (i : Fin (j+1)) : (p.1 i:ℕ)+(p.2 i:ℕ) = (q.1 i:ℕ)+(q.2 i:ℕ) :=
      congrArg (fun x : Dst => (x.1 i:ℕ)) h
    apply Prod.ext
    · funext i; exact Fin.ext (hl i)
    · funext i; exact Fin.ext (by have := hl i; have := ht i; omega)
  have hab (p : Src) : a p ≤ b (e p) := by
    unfold a
    split_ifs with h
    · have hc : (∑ i,(e p).1 i:ℕ)=2*N ∧ (∑ i,(e p).2 i:ℕ)=N := by
        constructor
        · change (∑ i, ((p.1 i:ℕ)+(p.2 i:ℕ)))=2*N
          rw [sum_add_distrib,h.1,h.2]
          omega
        · exact h.1
      simp only [b,hc,if_true,e]
      rfl
    · exact hbn (e p)
  change (∑ p, a p) ≤ profileWeight j N
  calc
    _ ≤ ∑ p, b (e p) := sum_le_sum fun p _ => hab p
    _ = ∑ q ∈ (univ : Finset Src).image e, b q := (sum_image he.injOn).symm
    _ ≤ ∑ q : Dst, b q := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => hbn q)
    _ = profileWeight j N := by
      rw [Fintype.sum_prod_type]
      unfold profileWeight
      apply sum_congr rfl
      intro t _
      by_cases h : (∑ i,(t i:ℕ))=2*N
      · simp [b,h,gapWeight]
      · simp [b,h]

/-- Weighted gap bound summed over all profiles, with the exponential factor
    extracted exactly. -/
theorem profileWeight_le_centralProfiles (j k : ℕ) (hj : j ≤ k) :
    profileWeight j (k-j) ≤ (4 * Real.sqrt ((j:ℝ)+1) / Real.sqrt ((k:ℝ)+1)) *
      (4:ℝ)^(2*(k-j)) * centralProfiles j (2*(k-j)) := by
  unfold profileWeight centralProfiles
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  by_cases h : (∑ i,(t i:ℕ))=2*(k-j)
  · simp only [h,if_true]
    have h1 := gapWeight_bound j k (2*(k-j)) (k-j) (fun i => (t i:ℕ))
      (fun i => Nat.lt_succ_iff.mp (t i).isLt) hj h
    have hprod : ∏ i, (Nat.centralBinom (t i:ℕ):ℝ) =
        (4:ℝ)^(2*(k-j)) * ∏ i, centralRatio (t i:ℕ) := by
      conv_rhs => arg 1; rw [← h]
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      unfold centralRatio
      field_simp
    rw [hprod] at h1
    linarith only [h1]
  · simp [h]

#print axioms interlaceWeight_le_profile
#print axioms profileWeight_le_centralProfiles
end R73
end
