import Saddle
open Finset Set
namespace Reflected.Saddle
noncomputable section

lemma projC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (h : IsCompact K) (r : X → Y → Prop)
    (c : IsClosed {p : X × Y | r p.1 p.2}) : IsClosed {x | ∃ y ∈ K, r x y} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h
  have a : Continuous (fun p : X × K => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ (c.preimage a) using 1
  ext x
  simp

variable {n : ℕ} {U : Set (M n)} {V : Set (Vec n)} {f : M n → Vec n → ℝ}
set_option maxHeartbeats 900000 in
lemma finiteGame {ι : Type} [Fintype ι] (ne : V.Nonempty) (cv : IsCompact V)
    (vv : Convex ℝ V) (cf : Continuous (fun p : M n × Vec n => f p.1 p.2))
    (fu : ∀ y ∈ V, ConvexOn ℝ U (fun A => f A y))
    (fv : ∀ A ∈ U, ConcaveOn ℝ V (f A))
    (v : ℝ) (lower : ∀ A ∈ U, ∃ y ∈ V, v ≤ f A y)
    (A : ι → M n) (ok : ∀ i, A i ∈ U) : ∃ y ∈ V, ∀ i, v ≤ f (A i) y := by
  classical
  let S : Set (ι → ℝ) := {z | ∃ y ∈ V, ∀ i, z i ≤ f (A i) y}
  have cl : IsClosed S := by
    apply projC cv (fun (z : ι → ℝ) y => ∀ i, z i ≤ f (A i) y)
    exact closedAll fun i => isClosed_le ((continuous_apply i).comp continuous_fst)
      (cf.comp (continuous_const.prodMk continuous_snd))
  have co : Convex ℝ S := by
    rintro x ⟨y,hy,h⟩ x' ⟨y',hy',h'⟩ a b ha hb hab
    refine ⟨_,vv hy hy' ha hb hab,fun i => ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (h i) ha)
      (mul_le_mul_of_nonneg_left (h' i) hb)).trans ((fv _ (ok i)).2 hy hy' ha hb hab)
  change (fun _ : ι => v) ∈ S
  by_contra bad
  obtain ⟨L,u,lt,gt⟩ := geometric_hahn_banach_closed_point co cl bad
  let e := fun i => (Pi.single i (1:ℝ) : ι → ℝ)
  let w := fun i => L (e i)
  obtain ⟨y,hy⟩ := ne
  let z := fun i => f (A i) y
  have hz := lt z ⟨y,hy,fun _ => le_rfl⟩
  have pos (i : ι) : 0 ≤ w i := by
    by_contra! neg
    let t := (L z - u) / w i
    have ht : 0 ≤ t := div_nonneg_of_nonpos (sub_nonpos.mpr hz.le) neg.le
    have ei : 0 ≤ e i := Pi.single_nonneg.mpr zero_le_one
    have hp := lt (z - t • e i) ⟨y,hy, fun j => sub_le_self (z j) (mul_nonneg ht (ei j))⟩
    rw [map_sub,map_smul,smul_eq_mul] at hp
    have he : t * L (e i) = L z - u := div_mul_cancel₀ _ neg.ne
    rw [he] at hp
    linarith
  have expL (x : ι → ℝ) : L x = ∑ i, w i * x i := by
    have ee : (∑ i, x i • e i) = x := by
      ext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    calc
      _ = L (∑ i, x i • e i) := congrArg L ee.symm
      _ = _ := by simp [map_sum,w,mul_comm]
  let W := ∑ i, w i
  have wp : 0 < W := by
    have nn : 0 ≤ W := sum_nonneg fun i _ => pos i
    by_contra! h
    have zz := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp (le_antisymm h nn)
    rw [expL] at hz gt
    simp [fun i => zz i (mem_univ i)] at hz gt
    linarith
  let p := fun i => W⁻¹ * w i
  have pn : ∀ i ∈ Finset.univ, 0 ≤ p i := fun i _ => mul_nonneg (inv_nonneg.mpr wp.le) (pos i)
  have ps : ∑ i, p i = 1 := by simp only [p,← Finset.mul_sum]; exact inv_mul_cancel₀ wp.ne'
  let B := ∑ i, p i • A i
  have hB : B ∈ U := (fu y hy).1.sum_mem pn ps (fun i _ => ok i)
  obtain ⟨r,hr,hrv⟩ := lower B hB
  have ep := (fu r hr).convex_epigraph.sum_mem (z := fun i => (A i, f (A i) r))
    pn ps (fun i _ => ⟨ok i,le_rfl⟩)
  have ej : f B r ≤ ∑ i, p i * f (A i) r := by
    simpa [B,Prod.fst_sum,Prod.snd_sum] using ep.2
  have hu := (lt (fun i => f (A i) r) ⟨r,hr,fun _ => le_rfl⟩).trans gt
  rw [expL,expL,← Finset.sum_mul] at hu
  have hv := mul_lt_mul_of_pos_left hu (inv_pos.mpr wp)
  change _ < W⁻¹ * (W * v) at hv
  rw [← mul_assoc,inv_mul_cancel₀ wp.ne',one_mul,Finset.mul_sum] at hv
  exact (hrv.trans ej).not_gt (by simpa only [p,mul_assoc] using hv)

theorem minimax (n : ℕ) : SionInput n := by
  classical
  intro U V f eu ev cu cv _ vv cf fu fv
  let T : Set ℝ := {t | ∃ A ∈ U, ∀ y : V, f A y.val ≤ t}
  have cl : IsClosed T := by
    apply projC cu (fun (t : ℝ) A => ∀ y : V, f A y.val ≤ t)
    exact closedAll fun y => isClosed_le
      (cf.comp (continuous_snd.prodMk (continuous_const (y := y.val)))) continuous_fst
  obtain ⟨p,hp,lo⟩ := (cu.prod cv).exists_isMinOn (eu.prod ev) cf.continuousOn
  have lb : BddBelow T := by
    refine ⟨f p.1 p.2,?_⟩
    rintro t ⟨A,hA,ht⟩
    exact (lo (show (A,p.2) ∈ U ×ˢ V from ⟨hA,hp.2⟩)).trans (ht ⟨p.2,hp.2⟩)
  have topA (A : M n) (hA : A ∈ U) : ∃ y ∈ V, f A y ∈ T := by
    have ca : Continuous (f A) := cf.comp ((continuous_const (y := A)).prodMk continuous_id)
    obtain ⟨y,hy,h⟩ := cv.exists_isMaxOn ev ca.continuousOn
    exact ⟨y,hy,A,hA,fun z => h z.property⟩
  obtain ⟨y₀,_,h₀⟩ := topA p.1 hp.1
  obtain ⟨A,hA,ma⟩ := cl.csInf_mem ⟨_,h₀⟩ lb
  have lower (B) (hB : B ∈ U) : ∃ y ∈ V, sInf T ≤ f B y := by
    obtain ⟨z,hz,h⟩ := topA B hB
    exact ⟨z,hz,csInf_le lb h⟩
  let C := fun B : U => {y | sInf T ≤ f B.val y}
  have hc (B : U) : IsClosed (C B) :=
    isClosed_le continuous_const (cf.comp ((continuous_const (y := B.val)).prodMk continuous_id))
  have fi (s : Finset U) : (V ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨z,hz,h⟩ := finiteGame ev cv vv cf fu fv _ lower
      (fun i : ↥s => i.val.val) (fun i => i.val.property)
    exact ⟨z,hz,mem_iInter₂.mpr (fun i hi => h ⟨i,hi⟩)⟩
  obtain ⟨y,hy,h⟩ := cv.inter_iInter_nonempty C hc fi
  have low (B) (hB : B ∈ U) : sInf T ≤ f B y := mem_iInter.mp h ⟨B,hB⟩
  exact ⟨A,hA,y,hy,fun z hz => (ma ⟨z,hz⟩).trans (low A hA),
    fun B hB => (ma ⟨y,hy⟩).trans (low B hB)⟩

theorem saddleFull [Nonempty (Fin n)] (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i) :
    ∃ A ∈ K d n, ∃ y ∈ Y n, (∀ z ∈ Y n, F A z ≤ F A y) ∧
      (∀ B ∈ K d n, F A y ≤ F B y) := saddle (minimax n) d hd

theorem pairFull [Nonempty (Fin n)] (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i)
    (A : M n) (y : Vec n) :
    primal d A ∧ dual d y ↔ A ∈ K d n ∧ y ∈ Y n ∧
      (∀ z ∈ Y n, F A z ≤ F A y) ∧ (∀ B ∈ K d n, F A y ≤ F B y) :=
  pair (minimax n) d hd A y

#print axioms projC
#print axioms finiteGame
#print axioms minimax
#print axioms saddleFull
#print axioms pairFull
end
end Reflected.Saddle
