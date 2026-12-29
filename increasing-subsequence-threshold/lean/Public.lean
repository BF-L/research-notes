import Conditional
open Filter Finset R73Sort
open scoped Topology
noncomputable section
namespace R73

def scale (n k : ℕ) : ℝ := (k:ℝ) / (n:ℝ)^((2:ℝ)/5)

lemma scale_eq (n k : ℕ) : (scale n k)^((5:ℝ)/2) = rho n k := by
  unfold scale rho
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num
  rw [show (5:ℝ)/2 = 2+1/2 by norm_num,
    Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
    Real.rpow_two, Real.sqrt_eq_rpow]

lemma raise_zero {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ n, 0 ≤ f n)
    (ha : 0 < a) (hab : b*a = 1)
    (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (f n)^a) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds (Real.rpow_pos_of_pos he b))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.rpow_nonneg (hf n) a)]
  simpa only [← Real.rpow_mul he.le,hab,Real.rpow_one] using
    Real.rpow_lt_rpow (hf n) hn ha

lemma raise_inf {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : b*a = 1)
    (h : Tendsto f atTop atTop) :
    Tendsto (fun n => (f n)^a) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  have hx : 0 ≤ max x 0 := le_max_right _ _
  filter_upwards [h.eventually_ge_atTop ((max x 0)^b)] with n hn
  apply le_trans (le_max_left x 0)
  simpa only [← Real.rpow_mul hx,hab,Real.rpow_one] using
    Real.rpow_le_rpow (Real.rpow_nonneg hx b) hn ha.le

def NormalizedConvergence (K : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
    ∑ q : R73Sort.Ω n, P q *
      (if ε ≤ |(Z (K n) q:ℝ) / (∑ p : R73Sort.Ω n, P p * (Z (K n) p:ℝ)) - c|
       then (1:ℝ) else 0)) atTop (𝓝 0)

variable {K : ℕ → ℕ}

lemma toL (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n) (c : ℝ) :
    NormalizedConvergence K c ↔ InProb K c := by
  have h (ε : ℝ) : (fun n => probDev n (K n) c ε) =ᶠ[atTop]
      (fun n => ∑ q : R73Sort.Ω n, P q *
      (if ε ≤ |(Z (K n) q:ℝ) / (∑ p : R73Sort.Ω n, P p * (Z (K n) p:ℝ)) - c|
       then (1:ℝ) else 0)) := by
    filter_upwards [hk] with n hn
    unfold probDev
    simp_rw [normalized hn.2]
  exact ⟨fun t ε he => (t ε he).congr' (h ε).symm,
         fun t ε he => (t ε he).congr' (h ε)⟩

lemma small {K : ℕ → ℕ} :
    Tendsto (fun n => rho n (K n)) atTop (𝓝 0) ↔
    Tendsto (fun n => scale n (K n)) atTop (𝓝 0) := by
  simp only [← scale_eq]
  constructor
  · intro h
    have r := raise_zero (fun n => by unfold scale; positivity :
      ∀ n, 0 ≤ (scale n (K n))^((5:ℝ)/2)) (a:=2/5) (b:=5/2) (by norm_num) (by norm_num) h
    have he (n : ℕ) : 0 ≤ scale n (K n) := by unfold scale; positivity
    simpa only [← Real.rpow_mul (he _),show (5:ℝ)/2*(2/5)=1 by norm_num,Real.rpow_one] using r
  · exact raise_zero (fun n => by unfold scale; positivity) (b:=2/5) (by norm_num) (by norm_num)

lemma large {K : ℕ → ℕ} :
    Tendsto (fun n => rho n (K n)) atTop atTop ↔
    Tendsto (fun n => scale n (K n)) atTop atTop := by
  simp only [← scale_eq]
  constructor
  · intro h
    have r := raise_inf (a:=2/5) (b:=5/2) (by norm_num) (by norm_num) h
    have he (n : ℕ) : 0 ≤ scale n (K n) := by unfold scale; positivity
    simpa only [← Real.rpow_mul (he _),show (5:ℝ)/2*(2/5)=1 by norm_num,Real.rpow_one] using r
  · exact raise_inf (b:=2/5) (by norm_num) (by norm_num)

theorem weak_necessary (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (h : NormalizedConvergence K 1) :
    Tendsto (fun n => scale n (K n)) atTop (𝓝 0) :=
  small.mp (necessary hk ((toL hk 1).mp h))

theorem supercritical_zero (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (h : Tendsto (fun n => scale n (K n)) atTop atTop) :
    NormalizedConvergence K 0 :=
  (toL hk 0).mpr (supercritical hk (large.mpr h))

theorem weak_iff_given_smallMoment (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (h : SmallMoment K) :
    NormalizedConvergence K 1 ↔ Tendsto (fun n => scale n (K n)) atTop (𝓝 0) :=
  (toL hk 1).trans ((conditional_weak hk h).trans small)

theorem zero_iff_given_windowMoment (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (h : WindowMoment K) :
    NormalizedConvergence K 0 ↔ Tendsto (fun n => scale n (K n)) atTop atTop :=
  (toL hk 0).trans ((conditional_zero hk h).trans large)

#print axioms weak_necessary
#print axioms supercritical_zero
#print axioms weak_iff_given_smallMoment
#print axioms zero_iff_given_windowMoment
end R73
end
