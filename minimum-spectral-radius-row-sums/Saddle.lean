import Reflected
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
open Finset
namespace Reflected.Saddle
noncomputable section
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := Fin n → Vec n
def K (d : ℕ → ℝ) (n : ℕ) : Set (M n) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = d i)}
def Y (n : ℕ) : Set (Vec n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
def F (A : M n) (x : Vec n) := ∑ i, ∑ j, A i j * (Real.sqrt (x i)*Real.sqrt (x j))

lemma gm {a b x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    a*(Real.sqrt x * Real.sqrt y)+b*(Real.sqrt z * Real.sqrt w) ≤
      Real.sqrt (a*x+b*z)*Real.sqrt (a*y+b*w) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have q := mul_nonneg (mul_nonneg ha hb)
    (sq_nonneg (Real.sqrt x * Real.sqrt w - Real.sqrt y * Real.sqrt z))
  have e (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (Real.sqrt u * Real.sqrt v)^2 = u*v := by rw [mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
  rw [sub_sq,e x w hx hw,e y z hy hz] at q
  rw [add_sq,mul_pow a,mul_pow b,e x y hx hy,e z w hz hw]
  linarith only [q]

lemma yc : Convex ℝ (Y n) := by
  intro x hx y hy a b ha hb h
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx.2,hy.2,mul_one,h]

lemma kc (d : ℕ → ℝ) : Convex ℝ (K d n) := by
  intro A hA B hB a b ha hb h
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hA.1 i j)) (mul_nonneg hb (hB.1 i j)),?_,?_⟩
  · intro i j; simp only [Pi.add_apply,Pi.smul_apply,hA.2.1 i j,hB.2.1 i j]
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hA.2.2,hB.2.2,← add_mul,h,one_mul]

lemma conc {d : ℕ → ℝ} {A : M n} (hA : A ∈ K d n) : ConcaveOn ℝ (Y n) (F A) := by
  refine ⟨yc,?_⟩
  intro x hx y hy a b ha hb _
  simp only [F,smul_eq_mul,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm a (A i j),mul_left_comm b (A i j),← mul_add]
  exact mul_le_mul_of_nonneg_left (gm ha hb (hx.1 i) (hx.1 j) (hy.1 i) (hy.1 j)) (hA.1 i j)

lemma lin (A B : M n) (a b : ℝ) (x : Vec n) :
    F (a • A + b • B) x = a*F A x+b*F B x := by
  simp only [F,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma existsK (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i) : (K d n).Nonempty := by
  refine ⟨fun i j => T d n i j, fun i j => nonneg d n hd i.isLt j.isLt,
    fun i j => sym d n i j,?_⟩
  intro i
  rw [Fin.sum_univ_eq_sum_range (T d n i), row d n hd i.isLt]
lemma existsY [Nonempty (Fin n)] : (Y n).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  exact ⟨fun j => if i=j then 1 else 0,fun j => by dsimp; split <;> norm_num, by simp⟩

lemma closedAll {X I : Type} [TopologicalSpace X] {p : I → X → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [show {x | ∀ i, p i x} = ⋂ i, {x | p i x} from by ext; simp]
  exact isClosed_iInter h
lemma compactY : IsCompact (Y n) := by
  apply (isCompact_Icc (a:=(0:Vec n)) (b:=fun _ => (1:ℝ))).of_isClosed_subset
  · unfold Y
    apply IsClosed.inter
    · exact closedAll (fun i => isClosed_le continuous_const (continuous_apply i))
    · exact isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
  · intro y hy
    exact ⟨hy.1,fun i => (single_le_sum (f:=y) (fun j _ => hy.1 j) (mem_univ i)).trans hy.2.le⟩
lemma compactK (d : ℕ → ℝ) : IsCompact (K d n) := by
  have app (i j : Fin n) : Continuous (fun A : M n => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  apply (isCompact_Icc (a:=(0:M n)) (b:=fun i _ => d i)).of_isClosed_subset
  · unfold K
    apply IsClosed.inter
    · exact closedAll (fun i => closedAll (fun j => isClosed_le continuous_const (app i j)))
    · apply IsClosed.inter
      · exact closedAll (fun i => closedAll (fun j => isClosed_eq (app i j) (app j i)))
      · exact closedAll fun i => isClosed_eq (continuous_finset_sum _ (fun j _ => app i j)) continuous_const
  · intro A h
    exact ⟨h.1, fun i j => (single_le_sum (f:=A i) (fun k _ => h.1 i k) (mem_univ j)).trans (h.2.2 i).le⟩
lemma cont : Continuous (fun p : M n × Vec n => F p.1 p.2) := by
  unfold F
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
    (((continuous_apply i).comp continuous_snd).sqrt.mul ((continuous_apply j).comp continuous_snd).sqrt)

theorem sqrtUnit {y : Vec n} (hy : y ∈ Y n) :
    (∀ i, 0 ≤ Real.sqrt (y i)) ∧ ∑ i, (Real.sqrt (y i))^2 = 1 :=
  ⟨fun _ => Real.sqrt_nonneg _, (sum_congr rfl fun i _ => Real.sq_sqrt (hy.1 i)).trans hy.2⟩

theorem squareUnit (A : M n) (x : Vec n) (hx : ∀ i, 0 ≤ x i) (unit : ∑ i, (x i)^2 = 1) :
    (fun i => (x i)^2) ∈ Y n ∧
    F A (fun i => (x i)^2) = ∑ i, ∑ j, A i j * (x i * x j) := by
  refine ⟨⟨fun i => sq_nonneg _,unit⟩,?_⟩
  unfold F
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Real.sqrt_sq (hx i),Real.sqrt_sq (hx j)]

#print axioms sqrtUnit
#print axioms squareUnit
def SionInput (n : ℕ) : Prop :=
  ∀ (U : Set (M n)) (V : Set (Vec n)) (f : M n → Vec n → ℝ),
    U.Nonempty → V.Nonempty → IsCompact U → IsCompact V →
    Convex ℝ U → Convex ℝ V → Continuous (fun p : M n × Vec n => f p.1 p.2) →
    (∀ y ∈ V, ConvexOn ℝ U (fun A => f A y)) →
    (∀ A ∈ U, ConcaveOn ℝ V (f A)) →
    ∃ A ∈ U, ∃ y ∈ V, (∀ z ∈ V, f A z ≤ f A y) ∧ (∀ B ∈ U, f A y ≤ f B y)

theorem saddle [Nonempty (Fin n)] (mm : SionInput n)
    (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i) :
    ∃ A ∈ K d n, ∃ y ∈ Y n, (∀ z ∈ Y n, F A z ≤ F A y) ∧
      (∀ B ∈ K d n, F A y ≤ F B y) := by
  apply mm _ _ _ (existsK d hd) existsY (compactK d) compactY (kc d) yc cont
  · intro y _
    refine ⟨kc d,?_⟩
    intro A _ B _ a b _ _ _
    exact (lin A B a b y).le
  · exact fun _ h => conc h

-- Value comparisons without extended-real extrema.
def primal (d : ℕ → ℝ) (A : M n) : Prop :=
  A ∈ K d n ∧ ∀ B ∈ K d n, ∀ y ∈ Y n, ∃ z ∈ Y n, F A y ≤ F B z
def dual (d : ℕ → ℝ) (y : Vec n) : Prop :=
  y ∈ Y n ∧ ∀ z ∈ Y n, ∀ B ∈ K d n, ∃ A ∈ K d n, F A z ≤ F B y

theorem pair [Nonempty (Fin n)] (mm : SionInput n)
    (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i)
    (A : M n) (y : Vec n) :
    primal d A ∧ dual d y ↔ A ∈ K d n ∧ y ∈ Y n ∧
      (∀ z ∈ Y n, F A z ≤ F A y) ∧ (∀ B ∈ K d n, F A y ≤ F B y) := by
  constructor
  · rintro ⟨⟨ha,pa⟩,hy,dy⟩
    obtain ⟨C,hc,u,hu,maxu,minc⟩ := saddle mm d hd
    have low (z) (hz : z ∈ Y n) : F A z ≤ F C u := by
      obtain ⟨w,hw,h⟩ := pa C hc z hz
      exact h.trans (maxu w hw)
    have high (B) (hb : B ∈ K d n) : F C u ≤ F B y := by
      obtain ⟨E,he,h⟩ := dy u hu B hb
      exact (minc E he).trans h
    exact ⟨ha,hy,fun z hz => (low z hz).trans (high A ha),
      fun B hb => (low y hy).trans (high B hb)⟩
  · rintro ⟨ha,hy,h1,h2⟩
    exact ⟨⟨ha,fun B hb z hz => ⟨y,hy,(h1 z hz).trans (h2 B hb)⟩⟩,
      hy,fun z hz B hb => ⟨A,ha,(h1 z hz).trans (h2 B hb)⟩⟩
#print axioms gm
#print axioms conc
#print axioms lin
#print axioms compactK
#print axioms compactY
#print axioms existsK
#print axioms cont
#print axioms saddle
#print axioms pair
#check geometric_hahn_banach_compact_closed
end
end Reflected.Saddle
