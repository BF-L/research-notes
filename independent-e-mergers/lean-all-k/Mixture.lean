import Adaptive
import Mathlib.Probability.Integration
open MeasureTheory ProbabilityTheory

namespace P6AllK
noncomputable section

theorem factor_bound (s : ℝ) (z : Cell) (hs : 0≤s ∧ s≤1) :
    0≤factor s z ∧ factor s z≤2 := by
  rcases z with ⟨u,v⟩
  cases u <;> cases v <;> norm_num [factor,value] <;>
    constructor <;> linarith [hs.1,hs.2]

theorem tree_bound (n : Nat) (t : Tree) (seen : Finset Nat)
    (hseen : seen ⊆ Finset.range n) (hl : t.legal n seen) (xs : List Cell) :
    0≤t.eval xs ∧ t.eval xs≤(2:ℝ)^(n-seen.card) := by
  induction t generalizing seen with
  | stop =>
    constructor
    · norm_num [Tree.eval]
    · change 1≤(2:ℝ)^(n-seen.card)
      exact one_le_pow₀ (by norm_num)
  | bet i s next ih =>
    obtain ⟨hi,hfresh,hs0,hs1,hn⟩ := hl
    have hsub : insert i seen ⊆ Finset.range n := Finset.insert_subset (Finset.mem_range.mpr hi) hseen
    have hcard : (insert i seen).card ≤ n := by
      simpa using Finset.card_le_card hsub
    have eq : n-seen.card = n-(insert i seen).card+1 := by
      rw [Finset.card_insert_of_not_mem hfresh] at hcard ⊢
      omega
    have ht := ih (coord xs i) (insert i seen) hsub (hn (coord xs i))
    have hs := factor_bound s (coord xs i) ⟨hs0,hs1⟩
    change 0≤factor s (coord xs i)*(next (coord xs i)).eval xs ∧
      factor s (coord xs i)*(next (coord xs i)).eval xs≤(2:ℝ)^(n-seen.card)
    constructor
    · exact mul_nonneg hs.1 ht.1
    · calc
        _ ≤ 2*(2:ℝ)^(n-(insert i seen).card) :=
          mul_le_mul hs.2 ht.2 ht.1 (by norm_num)
        _ = (2:ℝ)^(n-seen.card) := by rw [eq,pow_succ]; ring

theorem tree_initial_bound (n : Nat) (t : Tree) (C : ℝ) (hl : t.legal n ∅)
    (hc : 0≤C ∧ C≤1) (xs : List Cell) :
    0≤C*t.eval xs ∧ C*t.eval xs≤(2:ℝ)^n := by
  have h := tree_bound n t ∅ (Finset.empty_subset _) hl xs
  simp at h
  exact ⟨mul_nonneg hc.1 h.1, by
    calc
      _ ≤ 1*(2:ℝ)^n := mul_le_mul hc.2 h.2 h.1 (by norm_num)
      _ = _ := one_mul _⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sumWords_integrable (n : Nat) (f : List Cell → Ω → ℝ)
    (h : ∀ xs, xs.length=n → Integrable (f xs) μ) :
    Integrable (fun ω => sumWords n (fun xs => f xs ω)) μ := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    have H (z : Cell) := ih (fun xs => f (z::xs)) (fun xs hx => h _ (by simp [hx]))
    change Integrable (fun ω => fourSum (fun z => sumWords n (fun xs => f (z::xs) ω))) μ
    unfold fourSum
    exact (((H _).add (H _)).add (H _)).add (H _)

theorem sumWords_integral (n : Nat) (f : List Cell → Ω → ℝ)
    (h : ∀ xs, xs.length=n → Integrable (f xs) μ) :
    sumWords n (fun xs => ∫ ω, f xs ω ∂μ) =
      ∫ ω, sumWords n (fun xs => f xs ω) ∂μ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have H (z : Cell) := ih (fun xs => f (z::xs)) (fun xs hx => h _ (by simp [hx]))
    have HI (z : Cell) := sumWords_integrable n (fun xs => f (z::xs)) (fun xs hx => h _ (by simp [hx]))
    simp only [sumWords,fourSum,H]
    let A : Ω → ℝ := fun ω => sumWords n (fun xs => f ((false,false)::xs) ω)
    let B : Ω → ℝ := fun ω => sumWords n (fun xs => f ((false,true)::xs) ω)
    let D : Ω → ℝ := fun ω => sumWords n (fun xs => f ((true,true)::xs) ω)
    let E : Ω → ℝ := fun ω => sumWords n (fun xs => f ((true,false)::xs) ω)
    have hA : Integrable A μ := HI _
    have hB : Integrable B μ := HI _
    have hD : Integrable D μ := HI _
    have hE : Integrable E μ := HI _
    change (∫ ω, A ω ∂μ)+(∫ ω,B ω ∂μ)+(∫ ω,D ω ∂μ)+(∫ ω,E ω ∂μ) =
      ∫ ω, ((A+B+D) ω)+E ω ∂μ
    symm
    calc
      _ = (∫ ω, (A+B+D) ω ∂μ)+(∫ ω,E ω ∂μ) := integral_add ((hA.add hB).add hD) hE
      _ = ((∫ ω, (A+B) ω ∂μ)+(∫ ω,D ω ∂μ))+(∫ ω,E ω ∂μ) := by
        congr 1
        exact integral_add (hA.add hB) hD
      _ = _ := by
        congr 2
        exact integral_add hA hB


theorem qExpect_integral (n : Nat) (f : List Cell → Ω → ℝ)
    (h : ∀ xs, xs.length=n → Integrable (f xs) μ) :
    qExpect n (fun xs => ∫ ω, f xs ω ∂μ) =
      ∫ ω, qExpect n (fun xs => f xs ω) ∂μ := by
  unfold qExpect
  simp_rw [← integral_const_mul]
  rw [sumWords_integral n (fun xs ω => (rawWeight xs : ℝ)*f xs ω)
    (fun xs hx => (h xs hx).const_mul _)]
  rw [integral_div]

/-- Arbitrary probability mixtures of legal adaptive trees. Measurability
of terminal payoffs at each grid point is the original mixture hypothesis.
Integrability is proved from the uniform K-step bound. -/
theorem mixture_fair_allK (n : Nat) (t : Ω → Tree) (C : Ω → ℝ)
    (hl : ∀ ω, (t ω).legal n ∅) (hc : ∀ ω, 0≤C ω ∧ C ω≤1)
    (hCmeas : Measurable C)
    (hm : ∀ xs, xs.length=n → Measurable (fun ω => C ω*(t ω).eval xs)) :
    qExpect n (fun xs => ∫ ω, C ω*(t ω).eval xs ∂μ) ≤ 1 := by
  have HI (xs : List Cell) (hx : xs.length=n) : Integrable (fun ω => C ω*(t ω).eval xs) μ := by
    apply (integrable_const ((2:ℝ)^n)).mono (hm xs hx).aestronglyMeasurable
    apply ae_of_all
    intro ω
    have H := tree_initial_bound n (t ω) (C ω) (hl ω) (hc ω) xs
    change ‖C ω*(t ω).eval xs‖ ≤ ‖(2:ℝ)^n‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg H.1,abs_of_nonneg (pow_nonneg (by norm_num: (0:ℝ)≤2) n)]
    exact H.2
  rw [qExpect_integral n (fun xs ω => C ω*(t ω).eval xs) HI]
  simp_rw [tree_initial_fair n _ _ (hl _)]
  have hCI : Integrable C μ := by
    apply (integrable_const (1:ℝ)).mono hCmeas.aestronglyMeasurable
    apply ae_of_all
    intro ω
    simpa [Real.norm_eq_abs,abs_of_nonneg (hc ω).1] using (hc ω).2
  calc
    _ ≤ ∫ _ : Ω, (1:ℝ) ∂μ := integral_mono hCI (integrable_const _) (fun ω => (hc ω).2)
    _ = 1 := by simp


/-- The normalized payoff is valid for every independent product of
K≥2 submean grid marginals. -/
theorem allK_grid_valid (p q : SubLaw) (ps : List SubLaw) :
    gridExpect ((p::q::ps).map SubLaw.toLaw) (gridF0 (p::q::ps).length) ≤ 1 := by
  let n := (p::q::ps).length
  let laws := (p::q::ps).map SubLaw.toLaw
  have H : gridF0 n = fun xs => (divisor n)⁻¹*numerator xs := by
    funext xs
    unfold gridF0
    ring
  change gridExpect laws (gridF0 n) ≤ 1
  rw [H,gridExpect_mul]
  have h := allK_grid_payoff_submean p q ps
  have hnum : gridExpect laws numerator ≤ divisor n := h
  calc
    _ ≤ (divisor n)⁻¹*divisor n :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (divisor_pos n).le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt (divisor_pos n))

theorem allK_grid_no_mixture_domination (n : Nat) (t : Ω → Tree) (C : Ω → ℝ)
    (hl : ∀ ω, (t ω).legal n ∅) (hc : ∀ ω, 0≤C ω ∧ C ω≤1)
    (hCmeas : Measurable C)
    (hm : ∀ xs, xs.length=n → Measurable (fun ω => C ω*(t ω).eval xs)) :
    ¬ ∀ xs, xs.length=n →
      gridF0 n xs≤∫ ω, C ω*(t ω).eval xs ∂μ := by
  apply grid_no_domination
  exact mixture_fair_allK n t C hl hc hCmeas hm

#print axioms allK_grid_valid
#print axioms allK_grid_no_mixture_domination

#print axioms factor_bound
#print axioms tree_bound
#print axioms tree_initial_bound
#print axioms sumWords_integrable
#print axioms sumWords_integral
#print axioms qExpect_integral
#print axioms mixture_fair_allK
end
end P6AllK
