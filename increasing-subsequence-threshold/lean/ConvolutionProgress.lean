import VandermondeProgress
import Mathlib.Algebra.BigOperators.Fin
open Finset
open scoped Classical
noncomputable section
namespace R73

lemma gapMass_total_fin {t M : ℕ} (ht : t ≤ M) :
    ∑ l : Fin (M+1), gapMass t (l:ℕ) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact gapMass_total_padded ht

lemma gapMass_atMost_one_summand (t M N A : ℕ) :
    (∑ x : Fin (M+1), if (x:ℕ) + A = N then gapMass t (x:ℕ) else 0) ≤
    4 / Real.sqrt ((t:ℝ)+1) := by
  by_cases h : ∃ x : Fin (M+1), (x:ℕ)+A=N
  · obtain ⟨x,hx⟩ := h
    rw [sum_eq_single x]
    · simp only [hx,if_true]
      exact gapMass_bound t (x:ℕ)
    · intro y _ hy
      have hn : ¬ (y:ℕ)+A=N := by
        intro h'
        exact hy (Fin.ext (by omega))
      simp [hn]
    · simp
  · push_neg at h
    simp [h, show (0:ℝ) ≤ 4 / Real.sqrt ((t:ℝ)+1) by positivity]

/-- Finite convolution restricted to one prescribed total. -/
def gapConvolution (j M N : ℕ) (t : Fin (j+1) → ℕ) : ℝ :=
  ∑ f : Fin (j+1) → Fin (M+1), if (∑ i, (f i:ℕ)) = N then
    ∏ i, gapMass (t i) (f i:ℕ) else 0

/-- Conditioning on all but one coordinate: convolution cannot increase the
maximum point mass of any chosen component. -/
theorem gapConvolution_bound (j M N : ℕ) (t : Fin (j+1) → ℕ)
    (ht : ∀ i, t i ≤ M) (i : Fin (j+1)) :
    gapConvolution j M N t ≤ 4 / Real.sqrt ((t i:ℝ)+1) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (j+1) => Fin (M+1)) i
  let w (f : Fin j → Fin (M+1)) : ℝ := ∏ r : Fin j, gapMass (t (i.succAbove r)) (f r:ℕ)
  let g (f : Fin (j+1) → Fin (M+1)) : ℝ := if (∑ r, (f r:ℕ)) = N then
    ∏ r, gapMass (t r) (f r:ℕ) else 0
  let B : ℝ := 4 / Real.sqrt ((t i:ℝ)+1)
  have hw : ∀ f, 0 ≤ w f := fun f => prod_nonneg fun r _ => gapMass_nonneg _ _
  have hwtotal : ∑ f : Fin j → Fin (M+1), w f = 1 := by
    dsimp [w]
    calc
      _ = ∏ r : Fin j, ∑ x : Fin (M+1), gapMass (t (i.succAbove r)) (x:ℕ) := by
        simpa only [Fintype.piFinset_univ] using
          (Finset.sum_prod_piFinset (univ : Finset (Fin (M+1)))
            (fun (r : Fin j) (x : Fin (M+1)) => gapMass (t (i.succAbove r)) (x:ℕ)))
      _ = 1 := by
        simp_rw [show ∀ r : Fin j, (∑ x : Fin (M+1), gapMass (t (i.succAbove r)) (x:ℕ)) = 1 from
          fun r => gapMass_total_fin (ht (i.succAbove r))]
        simp
  have hg (x : Fin (M+1)) (f : Fin j → Fin (M+1)) :
      g (e (x,f)) = (if (x:ℕ)+(∑ r, (f r:ℕ)) = N then gapMass (t i) (x:ℕ) else 0)*w f := by
    unfold g w e
    rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,ite_mul,zero_mul]
  unfold gapConvolution
  change (∑ f, g f) ≤ B
  calc
    (∑ f, g f) = ∑ p : Fin (M+1) × (Fin j → Fin (M+1)), g (e p) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ x : Fin (M+1), ∑ f : Fin j → Fin (M+1), g (e (x,f)) := by rw [Fintype.sum_prod_type]
    _ = ∑ f : Fin j → Fin (M+1), ∑ x : Fin (M+1), g (e (x,f)) := sum_comm
    _ ≤ ∑ f : Fin j → Fin (M+1), B*w f := by
      apply sum_le_sum
      intro f _
      simp_rw [hg, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (gapMass_atMost_one_summand (t i) M N (∑ r,(f r:ℕ))) (hw f)
    _ = B := by rw [← mul_sum, hwtotal,mul_one]

#print axioms gapMass_total_fin
#print axioms gapMass_atMost_one_summand
#print axioms gapConvolution_bound
end R73
end
