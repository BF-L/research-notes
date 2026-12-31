import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace R082
noncomputable section
def t (r : ℝ) := 1-r/2
def eta (r : ℝ) := (t r)^2

theorem root_bounds {r : ℝ} (hr : 0 < r) (hs : r^2 = 2) :
    4/3 < r ∧ r < 3/2 := by
  constructor
  · by_contra! h
    have := (sq_le_sq₀ (le_of_lt hr) (by norm_num : (0:ℝ) ≤ 4/3)).mpr h
    nlinarith
  · by_contra! h
    have := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3/2) (le_of_lt hr)).mpr h
    nlinarith

theorem eta_identity {r : ℝ} (hr : 0 < r) (hs : r^2=2) :
    eta r * (6+4*r) = 1 := by
  unfold eta t
  nlinarith [congrArg (fun z : ℝ => z*r) hs]

theorem tt_identity {r : ℝ} (hs : r^2=2) : t r = r*(r-1)/2 := by
  unfold t
  nlinarith

/-- Strictly suboptimal for every other point in the restricted step domain.
The five inequalities here are the necessary constraints supplied by the
four explicit witnesses (the one-sided Huber is used twice). -/
theorem witness_forces {r a b c : ℝ}
    (hr : 0 < r) (hs : r^2=2)
    (ha : 0 ≤ a) (hb : r ≤ b) (hc : r ≤ c)
    (hHub : 1 ≤ eta r * (1+2*(a+b+c)))
    (hQuad : ((a-1)*(b-1)*(c-1))^2 ≤ eta r)
    (hOne : (min ((b-1)*(c-1)) 1)^2 ≤ eta r*(1+2*a))
    (hReverse : 2<a → ((a-1)/(1+b+c))^2 ≤ eta r)
    (hSwap : a = 3/2 → b = r → c = 1+r → r^2 ≤ eta r*(4+2*r)) :
    a=3/2 ∧ b=1+r ∧ c=r := by
  obtain ⟨hrlo,hrhi⟩ := root_bounds hr hs
  have hr1 : 1 < r := by linarith
  have ht : 0 < t r := by unfold t; linarith
  have ht1 : t r < 1/2 := by unfold t; linarith
  have hη : 0 < eta r := by unfold eta; exact pow_pos ht 2
  have hS : 5/2+2*r ≤ a+b+c := by
    have h := eta_identity hr hs
    by_contra! hnot
    have q := mul_lt_mul_of_pos_left (show 1+2*(a+b+c)<6+4*r by linarith) hη
    linarith
  let d : ℝ := r-1
  let B : ℝ := b-1
  let C : ℝ := c-1
  have hd : 0<d := by dsimp [d]; linarith
  have hB : d ≤ B := by dsimp [d,B]; linarith
  have hC : d ≤ C := by dsimp [d,C]; linarith
  have hB0 : 0≤B := le_trans (le_of_lt hd) hB
  have hC0 : 0≤C := le_trans (le_of_lt hd) hC
  have hBC0 : 0≤B*C := mul_nonneg hB0 hC0
  have hdBC : d*(B+C-d) ≤ B*C := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hC)]
  have hBC : d*(3/2+r-a) ≤ B*C := by
    apply le_trans _ hdBC
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hd)
    dsimp [B,C,d]
    linarith
  have htd : 2*t r = d*r := by
    dsimp [d]; rw [tt_identity hs]; ring
  change (((a-1)*B*C)^2 ≤ (t r)^2) at hQuad
  have hQ (hx : 1≤a) : (a-1)*B*C ≤ t r := by
    exact (sq_le_sq₀ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) hB0) hC0) (le_of_lt ht)).mp hQuad
  have haeq : a=3/2 := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hDr : d*r < B*C := by
        apply lt_of_lt_of_le _ hBC
        exact mul_lt_mul_of_pos_left (by linarith : r < 3/2+r-a) hd
      have hmin : 2*t r ≤ min (B*C) 1 := by
        apply le_min
        · linarith
        · linarith
      have hmin2 := (sq_le_sq₀ (show 0≤2*t r by linarith) (show 0≤min (B*C) 1 by linarith)).mpr hmin
      change (min (B*C) 1)^2 ≤ eta r*(1+2*a) at hOne
      have hsmall := mul_lt_mul_of_pos_left (by linarith : 1+2*a<4) hη
      unfold eta at hOne hsmall
      nlinarith only [hmin2,hOne,hsmall]
    · by_cases hale : a ≤ 2
      · have hq := hQ (by linarith)
        have hprod := mul_le_mul_of_nonneg_left hBC (show 0≤a-1 by linarith)
        have hfactor : 0 < d*(a-3/2)*(r+1-a) := by
          exact mul_pos (mul_pos hd (by linarith)) (by linarith)
        have hx : (a-1)*(d*(3/2+r-a)) - t r =
            d*(a-3/2)*(r+1-a) := by nlinarith only [htd]
        nlinarith only [hq,hprod,hfactor,hx]
      · have ha2 : 2<a := by linarith
        by_cases haR : a-1<r
        · have hq := hQ (by linarith)
          have hprod := mul_le_mul_of_nonneg_left hBC (show 0≤a-1 by linarith)
          have hfactor : 0 < d*(a-3/2)*(r+1-a) := by
            exact mul_pos (mul_pos hd (by linarith)) (by linarith)
          have hx : (a-1)*(d*(3/2+r-a)) - t r =
              d*(a-3/2)*(r+1-a) := by nlinarith only [htd]
          nlinarith only [hq,hprod,hfactor,hx]
        · have hA : r ≤ a-1 := le_of_not_gt haR
          by_cases hsum : 3≤b+c
          · have hq := hQ (by linarith)
            have hbc1 : d*(1-d)≤B*C := by
              apply le_trans _ hdBC
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hd)
              dsimp [B,C]; linarith
            have hbc1p := mul_le_mul_of_nonneg_left hbc1 (show 0≤r by linarith)
            have hprod := mul_le_mul_of_nonneg_right hA hBC0
            have hfactor : 0 < r*d*(1/2-d) := by
              apply mul_pos (mul_pos hr hd)
              dsimp [d]; linarith
            have hx : r*(d*(1-d))-t r=r*d*(1/2-d) := by nlinarith only [htd]
            nlinarith only [hq,hbc1p,hprod,hfactor,hx]
          · have hsumlt : b+c<3 := by linarith
            have hden : 0<1+b+c := by linarith
            have hnum : 0≤a-1 := by linarith
            have hbound := (sq_le_sq₀ (div_nonneg hnum (le_of_lt hden)) (le_of_lt ht)).mp (hReverse ha2)
            have hineq := (div_le_iff₀ hden).mp hbound
            have hsmall := mul_lt_mul_of_pos_left (by linarith : 1+b+c<4) ht
            have hx : 4*t r < r := by unfold t; linarith
            linarith only [hA,hineq,hsmall,hx]
  have hbcEq : B*C = d*r := by
    have hq := hQ (by linarith)
    rw [haeq] at hq hBC
    norm_num at hq hBC
    linarith only [hq,hBC,htd]
  have hsEq : B+C-d = r := by
    have hle : r≤B+C-d := by
      dsimp [B,C,d]
      linarith
    have hm := hdBC
    rw [hbcEq] at hm
    have hle2 := le_of_not_gt (show ¬ r<B+C-d from fun h => (not_lt_of_ge hm) (mul_lt_mul_of_pos_left h hd))
    linarith
  have hzero : (B-d)*(C-d)=0 := by
    calc
      _ = B*C-d*(B+C-d) := by ring
      _ = 0 := by rw [hbcEq,hsEq]; ring
  rcases mul_eq_zero.mp hzero with h | h
  · have hbEq : b=r := by dsimp [B,d] at h; linarith
    have hcEq : c=1+r := by dsimp [B,C,d] at hsEq; linarith
    have hm := hSwap haeq hbEq hcEq
    have hh := eta_identity hr hs
    have hsmall := mul_lt_mul_of_pos_left (show 4+2*r<6+4*r by linarith) hη
    linarith only [hm,hh,hsmall,hs]
  · have hcEq : c=r := by dsimp [C,d] at h; linarith
    have hbEq : b=1+r := by dsimp [B,C,d] at hsEq; linarith
    exact ⟨haeq,hbEq,hcEq⟩
end
end R082