import PoissonBasics
open scoped BigOperators
namespace P6AllK
noncomputable section

def capExpect (L : Nat) (g : Nat→ℝ) (r : ℝ) : ℝ :=
  (∑ j∈Finset.range L, pm r j*g j)+tailN L r*g L

theorem pm_partial (L : Nat) (r : ℝ) :
    (∑ j∈Finset.range L,pm r j)=Real.exp (-r)*expPoly L r := by
  rw [expPoly_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; unfold pm; ring

theorem cap_mass (L : Nat) (r : ℝ) : capExpect L (fun _ => 1) r=1 := by
  simp only [capExpect,mul_one]
  rw [pm_partial]
  unfold tailN
  ring

theorem cap_const (L : Nat) (r c : ℝ) : capExpect L (fun _ => c) r=c := by
  unfold capExpect
  rw [← Finset.sum_mul,pm_partial]
  unfold tailN
  ring

theorem cap_add (L : Nat) (r : ℝ) (f g : Nat→ℝ) :
    capExpect L (fun j=>f j+g j) r=capExpect L f r+capExpect L g r := by
  simp only [capExpect,mul_add,Finset.sum_add_distrib]; ring

theorem cap_mul (L : Nat) (r c : ℝ) (f : Nat→ℝ) :
    capExpect L (fun j=>c*f j) r=c*capExpect L f r := by
  unfold capExpect
  have H : (∑ j∈Finset.range L, pm r j*(c*f j)) =
      c*∑ j∈Finset.range L,pm r j*f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [H]
  ring

theorem cap_mono_fn (L : Nat) (r : ℝ) (hr : 0≤r) (f g : Nat→ℝ)
    (h : ∀ j≤L, f j≤g j) : capExpect L f r≤capExpect L g r := by
  unfold capExpect
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt (Finset.mem_range.mp hj))) (pm_nonneg r hr j)
  · exact mul_le_mul_of_nonneg_left (h L le_rfl) (tailN_bounds L r hr).1

theorem cap_bounds (L : Nat) (r : ℝ) (hr : 0≤r) (f : Nat→ℝ) (a b : ℝ)
    (hf : ∀ j≤L, a≤f j ∧ f j≤b) :
    a≤capExpect L f r ∧ capExpect L f r≤b := by
  have ha := cap_mono_fn L r hr (fun _ => a) f (fun j hj => (hf j hj).1)
  have hb := cap_mono_fn L r hr f (fun _ => b) (fun j hj => (hf j hj).2)
  rw [cap_const] at ha hb
  exact ⟨ha,hb⟩

theorem cap_telescope (L : Nat) (r : ℝ) (f : Nat→ℝ) :
    capExpect L f r=f 0+∑ j∈Finset.range L,(f (j+1)-f j)*tailN (j+1) r := by
  induction L with
  | zero => simp [capExpect,tailN_zero]
  | succ L ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    unfold capExpect
    rw [Finset.sum_range_succ]
    have h := tailN_diff L r
    rw [← h]
    ring

theorem cap_rate_mono (L : Nat) (r s : ℝ) (hr : 0≤r) (hrs : r≤s)
    (f : Nat→ℝ) (hf : ∀ j<L,f j≤f (j+1)) :
    capExpect L f r≤capExpect L f s := by
  rw [cap_telescope,cap_telescope]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left
    ((tailN_strict j).monotoneOn hr (hr.trans hrs) hrs)
    (sub_nonneg.mpr (hf _ (Finset.mem_range.mp hj)))

theorem cap_rate_strict (L : Nat) (hL : 0<L) (r s : ℝ) (hr : 0≤r) (hrs : r<s)
    (f : Nat→ℝ) (hf : ∀ j<L,f j≤f (j+1)) (hf0 : f 0<f 1) :
    capExpect L f r<capExpect L f s := by
  rw [cap_telescope,cap_telescope]
  apply add_lt_add_left
  apply Finset.sum_lt_sum
  · intro j hj
    exact mul_le_mul_of_nonneg_left ((tailN_strict j).monotoneOn hr (hr.trans hrs.le) hrs.le)
      (sub_nonneg.mpr (hf _ (Finset.mem_range.mp hj)))
  · refine ⟨0,Finset.mem_range.mpr hL,?_⟩
    exact mul_lt_mul_of_pos_left (tailN_strict 0 hr (hr.trans hrs.le) hrs) (sub_pos.mpr hf0)

/-- The capped finite distribution is exactly the full Poisson expectation of
the function extended to be constant after the cutoff. -/
theorem cap_hasSum (L : Nat) (r : ℝ) (hr : 0≤r) (f : Nat→ℝ) :
    HasSum (fun j : Nat => pm r j*f (min j L)) (capExpect L f r) := by
  have H := pm_sum r hr
  have Htail : HasSum (fun j : Nat => pm r (j+L)) (tailN L r) := by
    apply (hasSum_nat_add_iff L).mpr
    have he : tailN L r+∑ j∈Finset.range L, pm r j=1 := by rw [pm_partial]; unfold tailN; ring
    rw [he]
    exact H
  have HF := Htail.mul_right (f L)
  have heq : (fun j : Nat => pm r (j+L)*f (min (j+L) L)) = (fun j => pm r (j+L)*f L) := by
    funext j
    rw [min_eq_right (by omega)]
  rw [← heq] at HF
  have HE := (hasSum_nat_add_iff (f:=fun j : Nat => pm r j*f (min j L)) L).mp HF
  unfold capExpect
  have hs : (∑ i∈Finset.range L,pm r i*f (min i L))=∑ i∈Finset.range L,pm r i*f i := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hj))]
  rw [hs,add_comm] at HE
  exact HE

theorem cap_mean_le (L : Nat) (r : ℝ) (hr : 0≤r) :
    capExpect L (fun j => (j:ℝ)) r≤r := by
  have H := cap_hasSum L r hr (fun j => (j:ℝ))
  have Hr := pm_mean r hr
  calc
    _ = ∑' j : Nat, pm r j*((min j L:Nat):ℝ) := H.tsum_eq.symm
    _ ≤ ∑' j : Nat, (j:ℝ)*pm r j := by
      apply tsum_le_tsum _ H.summable Hr.summable
      intro j
      have h : ((min j L:Nat):ℝ)≤(j:ℝ) := by exact_mod_cast min_le_left j L
      rw [mul_comm (j:ℝ)]
      exact mul_le_mul_of_nonneg_left h (pm_nonneg r hr j)
    _ = r := Hr.tsum_eq

theorem cap_square_le (L : Nat) (r : ℝ) (hr : 0≤r) (hL : r≤(L:ℝ)) :
    capExpect L (fun j => ((j:ℝ)-r)^2) r≤r := by
  have H := cap_hasSum L r hr (fun j => ((j:ℝ)-r)^2)
  have Hr := pm_variance r hr
  calc
    _ = ∑' j : Nat, pm r j*(((min j L:Nat):ℝ)-r)^2 := H.tsum_eq.symm
    _ ≤ ∑' j : Nat, ((j:ℝ)-r)^2*pm r j := by
      apply tsum_le_tsum _ H.summable Hr.summable
      intro j
      rw [mul_comm (((j:ℝ)-r)^2)]
      apply mul_le_mul_of_nonneg_left _ (pm_nonneg r hr j)
      by_cases hj : j≤L
      · rw [min_eq_left hj]
      · rw [min_eq_right (by omega)]
        have hh : (L:ℝ)≤(j:ℝ) := by exact_mod_cast (by omega : L≤j)
        nlinarith [mul_nonneg (sub_nonneg.mpr (hL.trans hh)) (sub_nonneg.mpr hh),
          mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hh)]
    _ = r := Hr.tsum_eq


theorem expPoly_at_zero (n : Nat) : expPoly (n+1) 0=1 := by
  induction n with
  | zero => norm_num [expPoly]
  | succ n ih =>
    rw [expPoly,ih,zero_pow (Nat.succ_ne_zero n)]
    simp

theorem tailN_at_zero (n : Nat) : tailN (n+1) 0=0 := by
  simp [tailN,expPoly_at_zero]

theorem cap_at_zero (L : Nat) (f : Nat→ℝ) : capExpect L f 0=f 0 := by
  rw [cap_telescope]
  simp [tailN_at_zero]

/-- Expected capped absolute deviation is bounded by the Poisson standard
deviation, using a pointwise quadratic majorant and the exact variance. -/
theorem cap_abs_le (L : Nat) (r : ℝ) (hr : 0≤r) (hL : r≤(L:ℝ)) :
    capExpect L (fun j => |(j:ℝ)-r|) r≤Real.sqrt r := by
  by_cases hz : r=0
  · subst r
    rw [cap_at_zero]
    norm_num
  have hs : 0<Real.sqrt r := Real.sqrt_pos.2 (lt_of_le_of_ne hr (Ne.symm hz))
  have hs2 := Real.sq_sqrt hr
  let c : ℝ := (2*Real.sqrt r)⁻¹
  have hc : 0<c := inv_pos.mpr (by positivity)
  have hp (j : Nat) : |(j:ℝ)-r|≤c*((j-r)^2+r) := by
    dsimp [c]
    have h := sq_nonneg (|(j:ℝ)-r|-Real.sqrt r)
    rw [mul_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0<2*Real.sqrt r)).mpr
    nlinarith only [h,hs2,sq_abs ((j:ℝ)-r)]
  calc
    _ ≤ capExpect L (fun j => c*((j-r)^2+r)) r :=
      cap_mono_fn L r hr _ _ (fun j _=>hp j)
    _ = c*(capExpect L (fun j => (j-r)^2) r+r) := by rw [cap_mul,cap_add,cap_const]
    _ ≤ c*(r+r) := mul_le_mul_of_nonneg_left (add_le_add_right (cap_square_le L r hr hL) _) hc.le
    _ = Real.sqrt r := by
      dsimp [c]
      field_simp [ne_of_gt hs]
      nlinarith only [hs2]
#print axioms expPoly_at_zero
#print axioms tailN_at_zero
#print axioms cap_at_zero
#print axioms cap_abs_le
#print axioms pm_partial
#print axioms cap_mass
#print axioms cap_const
#print axioms cap_add
#print axioms cap_mul
#print axioms cap_mono_fn
#print axioms cap_bounds
#print axioms cap_telescope
#print axioms cap_rate_mono
#print axioms cap_rate_strict
#print axioms cap_hasSum
#print axioms cap_mean_le
#print axioms cap_square_le
end
end P6AllK
