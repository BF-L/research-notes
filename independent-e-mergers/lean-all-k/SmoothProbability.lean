import SmoothingError
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace P6AllK
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem smoothWeight_integrable (m : Nat) (X : Ω→ℝ) (hX : Measurable X) (z : Cell) :
    Integrable (fun ω => lawWeight (smoothLaw m (X ω)) z) μ := by
  apply (integrable_const (1:ℝ)).mono ((smoothWeight_measurable m z).comp hX).aestronglyMeasurable
  apply ae_of_all
  intro ω
  have H := lawWeight_bounds (smoothLaw m (X ω)) z
  simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2

def smoothMarginal (m : Nat) (X : Ω→ℝ) (hX : Measurable X) : Law := by
  let w : Cell→Ω→ℝ := fun z ω=>lawWeight (smoothLaw m (X ω)) z
  have hp (z : Cell) : 0≤∫ ω,w z ω ∂μ :=
    integral_nonneg (fun ω => (lawWeight_bounds (smoothLaw m (X ω)) z).1)
  have hI (z : Cell) : Integrable (w z) μ := smoothWeight_integrable m X hX z
  refine ⟨∫ ω,w (false,false) ω ∂μ,∫ ω,w (false,true) ω ∂μ,∫ ω,w (true,true) ω ∂μ,∫ ω,w (true,false) ω ∂μ,
    hp _,hp _,hp _,hp _,?_⟩
  let A := w (false,false)
  let B := w (false,true)
  let D := w (true,true)
  let E := w (true,false)
  have ha : Integrable A μ := hI _
  have hb : Integrable B μ := hI _
  have hd : Integrable D μ := hI _
  have he : Integrable E μ := hI _
  have H : (∫ ω,(A+B+D+E) ω ∂μ) =
      (∫ ω,A ω ∂μ)+(∫ ω,B ω ∂μ)+(∫ ω,D ω ∂μ)+(∫ ω,E ω ∂μ) := by
    calc
      _ = (∫ ω,(A+B+D) ω ∂μ)+(∫ ω,E ω ∂μ) := integral_add ((ha.add hb).add hd) he
      _ = ((∫ ω,(A+B) ω ∂μ)+(∫ ω,D ω ∂μ))+(∫ ω,E ω ∂μ) := by
        congr 1
        exact integral_add (ha.add hb) hd
      _ = _ := by congr 2; exact integral_add ha hb
  change (∫ ω,A ω ∂μ)+(∫ ω,B ω ∂μ)+(∫ ω,D ω ∂μ)+(∫ ω,E ω ∂μ)=1
  rw [← H]
  calc
    _ = ∫ _ : Ω,(1:ℝ) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      simp only [w,lawWeight,Bool.false_eq_true,if_false,if_true]
      exact (smoothLaw m (X ω)).mass
    _ = 1 := by simp

theorem smoothMarginal_weight (m : Nat) (X : Ω→ℝ) (hX : Measurable X) (z : Cell) :
    lawWeight (smoothMarginal (μ:=μ) m X hX) z = ∫ ω,lawWeight (smoothLaw m (X ω)) z ∂μ := by
  rcases z with ⟨s,a⟩; cases s <;> cases a <;> rfl

theorem smoothMarginal_submean (m : Nat) (hm : 0<m) (X : Ω→ℝ) (hX : Measurable X)
    (hI : Integrable X μ) (hn : ∀ᵐ ω ∂μ,0≤X ω) (hme : ∫ ω,X ω ∂μ ≤1) :
    lawMean (smoothMarginal (μ:=μ) m X hX)≤1 := by
  let w := fun z ω=>lawWeight (smoothLaw m (X ω)) z
  let B : Ω→ℝ := fun ω=>(1/2:ℝ)*w (false,true) ω
  let D : Ω→ℝ := fun ω=>(3/2:ℝ)*w (true,true) ω
  let E : Ω→ℝ := fun ω=>2*w (true,false) ω
  have hb : Integrable B μ := (smoothWeight_integrable (μ:=μ) m X hX (false,true)).const_mul _
  have hd : Integrable D μ := (smoothWeight_integrable (μ:=μ) m X hX (true,true)).const_mul _
  have he : Integrable E μ := (smoothWeight_integrable (μ:=μ) m X hX (true,false)).const_mul _
  have H : (∫ ω,(B+D+E) ω ∂μ)≤∫ ω,X ω ∂μ := by
    apply integral_mono_ae ((hb.add hd).add he) hI
    filter_upwards [hn] with ω h
    have HH := smoothLaw_mean_le m hm (X ω)
    rw [max_eq_right h] at HH
    unfold lawMean at HH
    simp only [Pi.add_apply,B,D,E,w,lawWeight,if_true,if_false,Bool.false_eq_true]
    linarith
  have Hsum : (∫ ω,(B+D+E) ω ∂μ) = (∫ ω,B ω ∂μ)+(∫ ω,D ω ∂μ)+(∫ ω,E ω ∂μ) := by
    calc
      _ = (∫ ω,(B+D) ω ∂μ)+(∫ ω,E ω ∂μ) := integral_add (hb.add hd) he
      _ = _ := by congr 1; exact integral_add hb hd
  rw [Hsum] at H
  simp only [B,D,E,integral_const_mul] at H

  have e : lawMean (smoothMarginal (μ:=μ) m X hX) =
    (∫ ω,w (false,true) ω ∂μ)/2+3*(∫ ω,w (true,true) ω ∂μ)/2+2*(∫ ω,w (true,false) ω ∂μ) := rfl
  rw [e]
  linarith

theorem smooth_word_factorization (m n : Nat) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (z : Fin n→Cell) :
    Integrable (fun ω=>listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) (List.ofFn z)) μ ∧
    (∫ ω,listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) (List.ofFn z) ∂μ)=
      listWeight (List.ofFn (fun i=>smoothMarginal (μ:=μ) m (X i) (hX i))) (List.ofFn z) := by
  let Y : Fin n→Ω→ℝ := fun i ω => lawWeight (smoothLaw m (X i ω)) (z i)
  have hY : ∀ i, Measurable (Y i) := fun i => (smoothWeight_measurable m (z i)).comp (hX i)
  have hYi : ∀ i, Integrable (Y i) μ := fun i=>smoothWeight_integrable m (X i) (hX i) (z i)
  have hYind : iIndepFun Y μ := hind.comp (fun i x=>lawWeight (smoothLaw m x) (z i))
    (fun i=>smoothWeight_measurable m (z i))
  have H := independent_integral_product Finset.univ Y hYind hY hYi
  simp only [listWeight_ofFn,smoothMarginal_weight]
  exact H

theorem smooth_word_factorization_list (m n : Nat) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (zs : List Cell) (hz : zs.length=n) :
    Integrable (fun ω=>listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) zs) μ ∧
    (∫ ω,listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) zs ∂μ)=
      listWeight (List.ofFn (fun i=>smoothMarginal (μ:=μ) m (X i) (hX i))) zs := by
  subst n
  let z : Fin zs.length→Cell := fun i=>zs[i]
  have he : List.ofFn z=zs := List.ofFn_getElem zs
  have H := smooth_word_factorization m zs.length X hX hind z
  rw [he] at H
  exact H

theorem smooth_word_measurable {Ω' : Type*} [MeasurableSpace Ω'] (m n : Nat)
    (X : Fin n→Ω'→ℝ) (hX : ∀ i, Measurable (X i)) (zs : List Cell) (hz : zs.length=n) :
    Measurable (fun ω=>listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) zs) := by
  subst n
  let z : Fin zs.length→Cell := fun i=>zs[i]
  have he : List.ofFn z=zs := List.ofFn_getElem zs
  have H : Measurable (fun ω=>listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) (List.ofFn z)) := by
    simp only [listWeight_ofFn]
    exact Finset.measurable_prod _ (fun i _=>(smoothWeight_measurable m (z i)).comp (hX i))
  rw [he] at H
  exact H

theorem smooth_numerator_form (m n : Nat) (x : Fin n→ℝ) :
    smoothNumerator m (List.ofFn x) =
      sumWords n (fun zs=>listWeight (List.ofFn (fun i=>smoothLaw m (x i))) zs*numerator zs) := by
  unfold smoothNumerator
  rw [map_ofFn_local,gridExpect_sumWords,List.length_ofFn]

theorem smooth_measurable (m n : Nat) {Ω' : Type*} [MeasurableSpace Ω'] (X : Fin n→Ω'→ℝ)
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω=>smoothF m (List.ofFn (fun i=>X i ω))) := by
  simp only [smoothF,List.length_ofFn,smooth_numerator_form]
  exact (sumWords_measurable n _ (fun zs hz=>(smooth_word_measurable m n X hX zs hz).mul_const _)).div_const _

theorem smooth_borel (m n : Nat) :
    Measurable (fun x : Fin n→ℝ => smoothF m (List.ofFn x)) := by
  exact smooth_measurable m n (fun i (x : Fin n→ℝ)=>x i) (fun i=>measurable_pi_apply i)

theorem integral_smooth_numerator (m n : Nat) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) :
    Integrable (fun ω=>smoothNumerator m (List.ofFn (fun i=>X i ω))) μ ∧
    (∫ ω,smoothNumerator m (List.ofFn (fun i=>X i ω)) ∂μ)=
      gridExpect (List.ofFn (fun i=>smoothMarginal (μ:=μ) m (X i) (hX i))) numerator := by
  let F : List Cell→Ω→ℝ := fun zs ω=>listWeight (List.ofFn (fun i=>smoothLaw m (X i ω))) zs*numerator zs
  have HF : ∀ zs, zs.length=n → Integrable (F zs) μ := fun zs hz=>
    (smooth_word_factorization_list m n X hX hind zs hz).1.mul_const _
  have H := sumWords_integral n F HF
  simp only [smooth_numerator_form]
  constructor
  · exact sumWords_integrable n F HF
  · rw [gridExpect_sumWords,List.length_ofFn,← H]
    apply sumWords_congr
    intro zs hz
    unfold F
    simp_rw [mul_comm _ (numerator zs)]
    rw [integral_const_mul,(smooth_word_factorization_list m n X hX hind zs hz).2]

theorem allK_smooth_valid (m n : Nat) (hm : 0<m) (hn : 2≤n) (X : Fin n→Ω→ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hI : ∀ i, Integrable (X i) μ) (hN : ∀ i, ∀ᵐ ω ∂μ,0≤X i ω)
    (hM : ∀ i, ∫ ω,X i ω ∂μ ≤1) :
    Integrable (fun ω=>smoothF m (List.ofFn (fun i=>X i ω))) μ ∧
    (∫ ω,smoothF m (List.ofFn (fun i=>X i ω)) ∂μ)≤1 := by
  let ps : List SubLaw := List.ofFn (fun i : Fin n=>⟨smoothMarginal (μ:=μ) m (X i) (hX i),
    smoothMarginal_submean m hm (X i) (hX i) (hI i) (hN i) (hM i)⟩)
  have hp : ps.length=n := List.length_ofFn
  have hps : ps.map SubLaw.toLaw=List.ofFn (fun i=>smoothMarginal (μ:=μ) m (X i) (hX i)) := by
    unfold ps; rw [map_ofFn_local]
  have H := integral_smooth_numerator m n X hX hind
  simp only [smoothF,List.length_ofFn]
  constructor
  · exact H.1.div_const _
  · rw [integral_div,H.2,← hps]
    have HV := normalized_grid_valid_list ps (by omega)
    rw [hp] at HV
    have eq : gridF0 n=fun zs=>(divisor n)⁻¹*numerator zs := by funext; unfold gridF0; ring
    rw [eq,gridExpect_mul] at HV
    rw [div_eq_mul_inv,mul_comm]
    exact HV

#print axioms smoothWeight_integrable
#print axioms smoothMarginal_weight
#print axioms smoothMarginal_submean
#print axioms smooth_word_factorization
#print axioms smooth_word_factorization_list
#print axioms smooth_word_measurable
#print axioms smooth_numerator_form
#print axioms smooth_measurable
#print axioms smooth_borel
#print axioms integral_smooth_numerator
#print axioms allK_smooth_valid
end
end P6AllK
