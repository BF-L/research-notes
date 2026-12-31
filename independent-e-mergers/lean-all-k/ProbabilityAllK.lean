import ContinuousAllK
import ProbabilityGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Integration

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace P6AllK
noncomputable section

def lawWeight (p : Law) (z : Cell) : ℝ :=
  if z.1 then (if z.2 then p.c else p.d) else (if z.2 then p.b else p.a)

def listWeight : List Law → List Cell → ℝ
  | [],[] => 1
  | p::ps,z::zs => lawWeight p z*listWeight ps zs
  | _,_ => 0

theorem linear_four (p : Law) (f : Cell → ℝ) :
    linearExpect p f=fourSum (fun z => lawWeight p z*f z) := by
  simp [linearExpect,fourSum,lawWeight]

theorem gridExpect_sumWords (ps : List Law) (f : List Cell → ℝ) :
    gridExpect ps f = sumWords ps.length (fun xs => listWeight ps xs*f xs) := by
  induction ps generalizing f with
  | nil => simp [gridExpect,sumWords,listWeight]
  | cons p ps ih =>
    simp only [gridExpect,List.length_cons,sumWords,linear_four,ih,listWeight]
    congr 1
    funext z
    simp_rw [mul_assoc]
    rw [sumWords_mul]

theorem listWeight_ofFn {n : Nat} (p : Fin n → Law) (z : Fin n → Cell) :
    listWeight (List.ofFn p) (List.ofFn z) = ∏ i, lawWeight (p i) (z i) := by
  induction n with
  | zero => simp [listWeight,List.ofFn_zero]
  | succ n ih => simp [List.ofFn_succ,listWeight,Fin.prod_univ_succ,ih]

theorem map_ofFn_local {n : Nat} {α β : Type*} (f : α→β) (a : Fin n→α) :
    (List.ofFn a).map f = List.ofFn (fun i => f (a i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,ih]

theorem lawWeight_measurable (z : Cell) : Measurable (fun x => lawWeight (lawAt x) z) := by
  rcases z with ⟨s,a⟩
  cases s <;> cases a
  · exact P6ProbabilityGrid.measurable_h0.comp (measurable_const.max measurable_id)
  · exact P6ProbabilityGrid.measurable_h1.comp (measurable_const.max measurable_id)
  · exact P6ProbabilityGrid.measurable_h3.comp (measurable_const.max measurable_id)
  · exact P6ProbabilityGrid.measurable_h2.comp (measurable_const.max measurable_id)

theorem lawWeight_bounds (p : Law) (z : Cell) : 0≤lawWeight p z ∧ lawWeight p z≤1 := by
  rcases z with ⟨s,a⟩
  cases s <;> cases a <;> simp [lawWeight] <;> constructor <;> linarith [p.ha,p.hb,p.hc,p.hd,p.mass]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem independent_integral_product {ι : Type*} (s : Finset ι) (Y : ι→Ω→ℝ)
    (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hI : ∀ i, Integrable (Y i) μ) :
    Integrable (fun ω => ∏ i∈s, Y i ω) μ ∧
      (∫ ω, ∏ i∈s, Y i ω ∂μ) = ∏ i∈s, ∫ ω, Y i ω ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [integrable_const]
  | cons j s hj ih =>
    have h := (iIndepFun.indepFun_finset_prod_of_not_mem hind hmeas hj).symm
    have hprod : Integrable (∏ i∈s,Y i) μ := by
      simpa only [← Finset.prod_apply] using ih.1
    have hint := h.integral_mul_of_integrable (hI j) hprod
    have hint' := h.integrable_mul (hI j) hprod
    simp only [Finset.prod_cons,← Finset.prod_apply]
    constructor
    · exact hint'
    · rw [hint]
      congr 1
      change (∫ ω, (∏ j∈s,Y j) ω ∂μ) = ∏ j∈s, ∫ ω, Y j ω ∂μ
      simpa only [Finset.prod_apply] using (show (∫ ω, ∏ j∈s,Y j ω ∂μ) = ∏ j∈s, ∫ ω, Y j ω ∂μ from ih.2)

theorem lawWeight_integrable (X : Ω→ℝ) (hX : Measurable X) (z : Cell) :
    Integrable (fun ω => lawWeight (lawAt (X ω)) z) μ := by
  apply (integrable_const (1:ℝ)).mono ((lawWeight_measurable z).comp hX).aestronglyMeasurable
  apply ae_of_all
  intro ω
  have hb := lawWeight_bounds (lawAt (X ω)) z
  simpa [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

def marginalLaw (X : Ω→ℝ) (hX : Measurable X) : Law := by
  let a := ∫ ω, lawWeight (lawAt (X ω)) (false,false) ∂μ
  let b := ∫ ω, lawWeight (lawAt (X ω)) (false,true) ∂μ
  let c := ∫ ω, lawWeight (lawAt (X ω)) (true,true) ∂μ
  let d := ∫ ω, lawWeight (lawAt (X ω)) (true,false) ∂μ
  have hp (z : Cell) : 0≤∫ ω, lawWeight (lawAt (X ω)) z ∂μ :=
    integral_nonneg (fun ω => (lawWeight_bounds (lawAt (X ω)) z).1)
  refine ⟨a,b,c,d,hp _,hp _,hp _,hp _,?_⟩
  let Y : Ω→ℝ := fun ω => max 0 (X ω)
  have hY : Measurable Y := measurable_const.max hX
  have hyn : ∀ᵐ ω ∂μ, 0≤Y ω := ae_of_all _ (fun ω => le_max_left _ _)
  exact P6ProbabilityGrid.marginal_mass Y hY hyn

theorem marginalLaw_weight (X : Ω→ℝ) (hX : Measurable X) (z : Cell) :
    lawWeight (marginalLaw (μ:=μ) X hX) z = ∫ ω, lawWeight (lawAt (X ω)) z ∂μ := by
  rcases z with ⟨s,a⟩
  cases s <;> cases a <;> rfl

theorem marginalLaw_submean (X : Ω→ℝ) (hX : Measurable X) (hI : Integrable X μ)
    (hn : ∀ᵐ ω ∂μ, 0≤X ω) (hm : ∫ ω, X ω ∂μ ≤1) :
    lawMean (marginalLaw (μ:=μ) X hX)≤1 := by
  let Y : Ω→ℝ := fun ω=>max 0 (X ω)
  have heq : X =ᵐ[μ] Y := by filter_upwards [hn] with ω h; exact (max_eq_right h).symm
  have hY : Measurable Y := measurable_const.max hX
  have hyn : ∀ᵐ ω ∂μ, 0≤Y ω := ae_of_all _ (fun ω => le_max_left _ _)
  have hYi := hI.congr heq
  have hYm : ∫ ω, Y ω ∂μ ≤1 := by rw [← integral_congr_ae heq]; exact hm
  exact P6ProbabilityGrid.marginal_submean Y hY hYi hyn hYm

/-- Exact factorization for every finite word, and integrability of its product
of interpolation weights. -/
theorem word_factorization (n : Nat) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (z : Fin n→Cell) :
    Integrable (fun ω => listWeight (List.ofFn (fun i => lawAt (X i ω))) (List.ofFn z)) μ ∧
    (∫ ω, listWeight (List.ofFn (fun i => lawAt (X i ω))) (List.ofFn z) ∂μ) =
      listWeight (List.ofFn (fun i => marginalLaw (μ:=μ) (X i) (hX i))) (List.ofFn z) := by
  let Y : Fin n→Ω→ℝ := fun i ω => lawWeight (lawAt (X i ω)) (z i)
  have hY : ∀ i, Measurable (Y i) := fun i => (lawWeight_measurable (z i)).comp (hX i)
  have hYi : ∀ i, Integrable (Y i) μ := fun i => lawWeight_integrable (X i) (hX i) (z i)
  have hYind : iIndepFun Y μ := hind.comp (fun i x => lawWeight (lawAt x) (z i))
    (fun i => lawWeight_measurable (z i))
  have H := independent_integral_product Finset.univ Y hYind hY hYi
  simp only [listWeight_ofFn,marginalLaw_weight]
  exact H


theorem word_factorization_list (n : Nat) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (zs : List Cell) (hz : zs.length=n) :
    Integrable (fun ω => listWeight (List.ofFn (fun i => lawAt (X i ω))) zs) μ ∧
    (∫ ω, listWeight (List.ofFn (fun i => lawAt (X i ω))) zs ∂μ) =
      listWeight (List.ofFn (fun i => marginalLaw (μ:=μ) (X i) (hX i))) zs := by
  subst n
  let z : Fin zs.length→Cell := fun i => zs[i]
  have he : List.ofFn z=zs := List.ofFn_getElem zs
  have H := word_factorization zs.length X hX hind z
  rw [he] at H
  exact H

theorem sumWords_measurable (n : Nat) {Ω' : Type*} [MeasurableSpace Ω']
    (f : List Cell→Ω'→ℝ) (h : ∀ xs, xs.length=n → Measurable (f xs)) :
    Measurable (fun ω => sumWords n (fun xs => f xs ω)) := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    have H (z : Cell) := ih (fun xs => f (z::xs)) (fun xs hx => h _ (by simp [hx]))
    change Measurable (fun ω => fourSum (fun z => sumWords n (fun xs => f (z::xs) ω)))
    unfold fourSum
    exact (((H _).add (H _)).add (H _)).add (H _)

theorem word_measurable {Ω' : Type*} [MeasurableSpace Ω'] (n : Nat) (X : Fin n→Ω'→ℝ)
    (hX : ∀ i, Measurable (X i)) (zs : List Cell) (hz : zs.length=n) :
    Measurable (fun ω => listWeight (List.ofFn (fun i => lawAt (X i ω))) zs) := by
  subst n
  let z : Fin zs.length→Cell := fun i => zs[i]
  have he : List.ofFn z=zs := List.ofFn_getElem zs
  have H : Measurable (fun ω => listWeight (List.ofFn (fun i => lawAt (X i ω))) (List.ofFn z)) := by
    simp only [listWeight_ofFn]
    exact Finset.measurable_prod _ (fun i _ => (lawWeight_measurable (z i)).comp (hX i))
  rw [he] at H
  exact H

theorem interpolated_numerator_form (n : Nat) (x : Fin n→ℝ) :
    interpolatedNumerator (List.ofFn x) =
      sumWords n (fun zs => listWeight (List.ofFn (fun i => lawAt (x i))) zs * numerator zs) := by
  unfold interpolatedNumerator
  rw [map_ofFn_local,gridExpect_sumWords,List.length_ofFn]

theorem continuous_measurable (n : Nat) {Ω' : Type*} [MeasurableSpace Ω'] (X : Fin n→Ω'→ℝ)
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω => continuousF0 (List.ofFn (fun i => X i ω))) := by
  simp only [continuousF0,List.length_ofFn,interpolated_numerator_form]
  exact (sumWords_measurable n _ (fun zs hz => (word_measurable n X hX zs hz).mul_const _)).div_const _

theorem continuous_borel (n : Nat) :
    Measurable (fun x : Fin n→ℝ => continuousF0 (List.ofFn x)) := by
  exact continuous_measurable n (fun i (x : Fin n→ℝ) => x i) (fun i => measurable_pi_apply i)

theorem integral_interpolated_numerator (n : Nat) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) :
    Integrable (fun ω => interpolatedNumerator (List.ofFn (fun i => X i ω))) μ ∧
    (∫ ω, interpolatedNumerator (List.ofFn (fun i => X i ω)) ∂μ) =
       gridExpect (List.ofFn (fun i => marginalLaw (μ:=μ) (X i) (hX i))) numerator := by
  let F : List Cell→Ω→ℝ := fun zs ω => listWeight (List.ofFn (fun i => lawAt (X i ω))) zs*numerator zs
  have HF : ∀ zs, zs.length=n → Integrable (F zs) μ := fun zs hz =>
    (word_factorization_list n X hX hind zs hz).1.mul_const _
  have H := sumWords_integral n F HF
  simp only [interpolated_numerator_form]
  constructor
  · exact sumWords_integrable n F HF
  · rw [gridExpect_sumWords,List.length_ofFn]
    rw [← H]
    apply sumWords_congr
    intro zs hz
    unfold F
    simp_rw [mul_comm _ (numerator zs)]
    rw [integral_const_mul,(word_factorization_list n X hX hind zs hz).2]

theorem normalized_grid_valid_list (ps : List SubLaw) (hn : 2≤ps.length) :
    gridExpect (ps.map SubLaw.toLaw) (gridF0 ps.length) ≤ 1 := by
  cases ps with
  | nil => simp at hn
  | cons p ps =>
    cases ps with
    | nil => simp at hn
    | cons q ps => exact allK_grid_valid p q ps

theorem allK_real_valid (n : Nat) (hn : 2≤n) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hI : ∀ i, Integrable (X i) μ) (hN : ∀ i, ∀ᵐ ω ∂μ, 0≤X i ω)
    (hM : ∀ i, ∫ ω, X i ω ∂μ ≤1) :
    Integrable (fun ω => continuousF0 (List.ofFn (fun i => X i ω))) μ ∧
    (∫ ω, continuousF0 (List.ofFn (fun i => X i ω)) ∂μ) ≤ 1 := by
  let ps : List SubLaw := List.ofFn (fun i : Fin n =>
    ⟨marginalLaw (μ:=μ) (X i) (hX i),marginalLaw_submean (X i) (hX i) (hI i) (hN i) (hM i)⟩)
  have hp : ps.length=n := List.length_ofFn
  have hps : ps.map SubLaw.toLaw=List.ofFn (fun i => marginalLaw (μ:=μ) (X i) (hX i)) := by
    unfold ps
    rw [map_ofFn_local]
  have H := integral_interpolated_numerator n X hX hind
  simp only [continuousF0,List.length_ofFn]
  constructor
  · exact H.1.div_const _
  · rw [integral_div,H.2,← hps]
    have HV := normalized_grid_valid_list ps (by omega)
    rw [hp] at HV
    have eq : gridF0 n = fun zs => (divisor n)⁻¹*numerator zs := by funext; unfold gridF0; ring
    rw [eq,gridExpect_mul] at HV
    rw [div_eq_mul_inv,mul_comm]
    exact HV

theorem allK_continuous_no_domination (n : Nat) (t : Ω→Tree) (C : Ω→ℝ)
    (hl : ∀ ω, (t ω).legal n ∅) (hc : ∀ ω, 0≤C ω ∧ C ω≤1)
    (hCmeas : Measurable C)
    (hm : ∀ xs, xs.length=n → Measurable (fun ω => C ω*(t ω).eval xs))
    (M : List ℝ→ℝ)
    (hM : ∀ zs, zs.length=n → M (zs.map value)=∫ ω, C ω*(t ω).eval zs ∂μ) :
    ¬ ∀ xs, xs.length=n → (∀ x ∈ xs, 0≤x) → continuousF0 xs≤M xs := by
  intro h
  apply allK_grid_no_mixture_domination (μ:=μ) n t C hl hc hCmeas hm
  intro zs hz
  have H := h (zs.map value) (by simpa using hz) (fun x hx => by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact (values_bounds z).1)
  rw [continuousF0_on_grid,hz,hM zs hz] at H
  exact H

#print axioms word_factorization_list
#print axioms sumWords_measurable
#print axioms word_measurable
#print axioms interpolated_numerator_form
#print axioms continuous_measurable
#print axioms continuous_borel
#print axioms integral_interpolated_numerator
#print axioms normalized_grid_valid_list
#print axioms allK_real_valid
#print axioms allK_continuous_no_domination
#print axioms linear_four
#print axioms gridExpect_sumWords
#print axioms listWeight_ofFn
#print axioms map_ofFn_local
#print axioms lawWeight_measurable
#print axioms lawWeight_bounds
#print axioms independent_integral_product
#print axioms lawWeight_integrable
#print axioms marginalLaw_weight
#print axioms marginalLaw_submean
#print axioms word_factorization
end
end P6AllK
