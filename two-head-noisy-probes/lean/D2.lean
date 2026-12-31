import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AttnProbes

structure TwoHead (M : ℝ) where
  w : ℝ
  s : ℝ
  r : ℝ
  hw : 0 < w
  hw' : w < 1
  hs : M⁻¹ ≤ s ∧ s ≤ M
  hr : M⁻¹ ≤ r ∧ r ≤ M

noncomputable def atom (s t : ℝ) : ℝ := t / (t + s)

noncomputable def TwoHead.response {M : ℝ} (F : TwoHead M) (t : ℝ) : ℝ :=
  F.w * atom F.s t + (1 - F.w) * atom F.r t

private theorem invBounds {M x : ℝ} (hM : 0 < M)
    (hx : M⁻¹ ≤ x ∧ x ≤ M) : M⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ M := by
  have hp : 0 < M⁻¹ := inv_pos.mpr hM
  have h : 0 < x := hp.trans_le hx.1
  refine ⟨(inv_le_inv₀ hM h).mpr hx.2, ?_⟩
  simpa only [inv_inv] using (inv_le_inv₀ h hp).mpr hx.1

noncomputable def TwoHead.flip {M : ℝ} (F : TwoHead M) (hM : 0 < M) : TwoHead M :=
  ⟨F.w, F.s⁻¹, F.r⁻¹, F.hw, F.hw', invBounds hM F.hs, invBounds hM F.hr⟩

private theorem atomFlip {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    atom s⁻¹ t = 1 - atom s t⁻¹ := by
  unfold atom
  have h₁ := add_pos ht (inv_pos.mpr hs)
  have h₂ := add_pos (inv_pos.mpr ht) hs
  field_simp [hs.ne', ht.ne', h₁.ne', h₂.ne'] <;> ring

theorem responseFlip {M : ℝ} (F : TwoHead M) (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    (F.flip hM).response t = 1 - F.response t⁻¹ := by
  have hp : 0 < M⁻¹ := inv_pos.mpr hM
  simp only [TwoHead.response, TwoHead.flip]
  rw [atomFlip (hp.trans_le F.hs.1) ht, atomFlip (hp.trans_le F.hr.1) ht]
  ring

theorem gapFlip {M : ℝ} (F G : TwoHead M) (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) :
    |(F.flip hM).response t - (G.flip hM).response t| =
      |F.response t⁻¹ - G.response t⁻¹| := by
  rw [responseFlip F hM ht, responseFlip G hM ht]
  rw [show 1 - F.response t⁻¹ - (1 - G.response t⁻¹) =
    G.response t⁻¹ - F.response t⁻¹ by ring, abs_sub_comm]

#check responseFlip
#print axioms responseFlip
#check gapFlip
#print axioms gapFlip

end AttnProbes
