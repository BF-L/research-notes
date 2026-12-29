import Bridge
open Filter Finset R73Sort
open scoped Topology
noncomputable section
namespace R73

def rho (n k : ℕ) : ℝ := (k:ℝ)^2 * Real.sqrt k / n

theorem tv_le_one {n k : ℕ} (hk : k ≤ n) : TV n k ≤ 1 := by
  apply sub_nonneg.mp
  rw [tv_overlap hk]
  exact sum_nonneg fun i _ => mul_nonneg (P_pos i).le (le_min zero_le_one (L_nonneg _ _))

private lemma scaled_lower {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    {a : ℝ} (ha : 0 < a) :
    let v := 4*(a/rho n k) + 6/(k:ℝ)^2
    1 - (2*(a/Real.sqrt k)+3/n+1/(Real.sqrt 3*a)) - 9/4*Real.sqrt v ≤ TV n k := by
  intro v
  have hn' : 0 < (n:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have hv : 0 < v := by unfold v rho; positivity
  have ht := Real.sqrt_pos.mpr hv
  have h0 : Bands.variance (X n ⌈a*n/Real.sqrt k⌉₊) ≤ v*k^2 := by
    apply (Bands.scaled_band hn k ha.le).2.trans_eq
    unfold v rho
    field_simp
    ring
  have h := master hn hk hkn ha ht h0
  have e : v/(4*Real.sqrt v) = Real.sqrt v/4 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt hv.le]
  rw [e] at h
  linarith [mul_le_mul_of_nonneg_left (tv_le_one hkn) ht.le]

theorem separation {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (hr : Tendsto (fun n => rho n (K n)) atTop atTop) :
    Tendsto (fun n => TV n (K n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun n => (K n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hk,hr.eventually_ge_atTop (b^2)] with n h g
    obtain ⟨pos,le⟩ := h
    have hn1 : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le pos le)
    have h1 : (1:ℝ) ≤ K n := by exact_mod_cast pos
    have h2 : (K n : ℝ) ≤ n := by exact_mod_cast le
    have h3 : Real.sqrt (K n) ≤ (n:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hn1.le, by nlinarith⟩
    have g' : b^2 ≤ (K n : ℝ)^2 :=
      g.trans ((div_le_iff₀ hn1).mpr (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
    exact le_of_sq_le_sq g' (by positivity)
  let a n := Analysis.bandScale (rho n (K n)) (K n)
  let v n := 4*(a n/rho n (K n)) + 6/(K n:ℝ)^2
  obtain ⟨hpos,_,hu,hw⟩ := Analysis.bandLimits hr hK
  have hv : Tendsto v atTop (𝓝 0) := (Analysis.tailErrorLimits hr hK hn).1
  have ht : Tendsto (fun n => 2*(a n/Real.sqrt (K n))+3/(n:ℝ)+1/(Real.sqrt 3*a n))
      atTop (𝓝 0) := by
    have he := ((hu.const_mul 2).add (hn.inv_tendsto_atTop.const_mul 3)).add
      (hw.const_mul (Real.sqrt 3)⁻¹)
    simpa [a,div_eq_mul_inv,mul_comm] using he
  have low := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub ht).sub (hv.sqrt.const_mul (9/4))
  simp only [sub_zero, Real.sqrt_zero, mul_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [hk, eventually_ge_atTop 2, hpos.eventually_gt_atTop 0] with n h g p
    exact scaled_lower g h.1 h.2 p
  · filter_upwards [hk] with n h
    exact tv_le_one h.2

#print axioms separation
def probDev (n k : ℕ) (c ε : ℝ) : ℝ :=
  ∑ q : R73Sort.Ω n, P q * (if ε ≤ |L k q - c| then (1:ℝ) else 0)

def InProb (K : ℕ → ℕ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => probDev n (K n) c ε) atTop (𝓝 0)

lemma nonneg_dev (n k : ℕ) (c ε : ℝ) : 0 ≤ probDev n k c ε := by
  apply sum_nonneg
  intro q _
  apply mul_nonneg (P_pos q).le
  split <;> norm_num

theorem supercritical {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (hr : Tendsto (fun n => rho n (K n)) atTop atTop) : InProb K 0 := by
  intro ε hε
  have h := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (separation hk hr)).div_const (min 1 ε)
  simp only [sub_self,zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => nonneg_dev _ _ _ _
  filter_upwards [hk] with n hkn
  rw [le_div_iff₀ (lt_min zero_lt_one hε), tv_overlap hkn.2, probDev, sum_mul]
  apply sum_le_sum
  intro q _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P_pos q).le
  rw [sub_zero, abs_of_nonneg (L_nonneg _ _)]
  split
  next hq => rw [one_mul]; exact min_le_min le_rfl hq
  next => rw [zero_mul]; exact le_min zero_le_one (L_nonneg _ _)

lemma tv_small {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (h : InProb K 1) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, TV n (K n) < ε := by
  filter_upwards [hk, (h (ε/2) (by positivity)).eventually (gt_mem_nhds (half_pos hε))] with n hn hdev
  have b : TV n (K n) ≤ probDev n (K n) 1 (ε/2) + ε/2 := by
    rw [tv_loss hn.2, probDev]
    have e : ε/2 = ∑ q : R73Sort.Ω n, P q * (ε/2) := by rw [← sum_mul,P_total,one_mul]
    conv => rhs; arg 2; rw [e]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P_pos q).le
    have g := L_nonneg (K n) q
    split
    · exact max_le (by linarith) (by linarith)
    next a =>
      have y := (abs_lt.mp (lt_of_not_ge a)).1
      exact max_le (by linarith) (by linarith)
  change probDev n (K n) 1 (ε/2) < ε/2 at hdev
  linarith

theorem finite_rho {n k : ℕ} (hk : 400 ≤ k) (hkn : k ≤ n) :
    1 / (16+240/rho n k) ≤ TV n k := by
  apply le_trans _ (finite_TV hk hkn)
  apply le_of_eq
  have g : 0 < k := by omega
  have f : 0 < n := by omega
  unfold rho
  field_simp
  ring

theorem necessary {K : ℕ → ℕ} (hk : ∀ᶠ n in atTop, 0 < K n ∧ K n ≤ n)
    (h : InProb K 1) : Tendsto (fun n => rho n (K n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hk,tv_small hk h (1/(16+240/ε)) (by positivity),
    hn.eventually_gt_atTop (400^2*20/ε)] with n hh ht hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold rho; positivity : 0 ≤ rho n (K n))]
  by_cases g : 400 ≤ K n
  · by_contra! he'
    have lower := finite_rho g hh.2
    have hp := he.trans_le he'
    have u := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 240) he he'
    exact not_le.mpr ht ((one_div_le_one_div_of_le (by positivity) (add_le_add_left u 16)).trans lower)
  · have h1 : (K n:ℝ) < 400 := by exact_mod_cast (lt_of_not_ge g)
    have h2 : Real.sqrt (K n) ≤ 20 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hn0 : 0 < n := lt_of_lt_of_le hh.1 hh.2
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mpr
    calc
      _ ≤ (400:ℝ)^2*20 := mul_le_mul (pow_le_pow_left₀ (by positivity) h1.le 2)
        h2 (by positivity) (by positivity)
      _ < _ := by rw [mul_comm ε]; exact (div_lt_iff₀ he).mp hn'

#print axioms supercritical
#print axioms necessary

end R73
end
