import Value35
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Algebra.Spectrum.Basic
open Finset
namespace SpectralSlice
variable {ι : Type*} [Fintype ι]
theorem scaledRows (A : ι → ι → ℝ) (x : ι → ℝ) (l : ℝ)
    (hx : ∀ i, 0 < x i) (he : ∀ i, ∑ j, A i j * x j = l * x i) (i : ι) :
    ∑ j, (A i j * x j / x i) = l := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, he i]
  field_simp [(hx i).ne']
theorem eigenBound (A : ι → ι → ℝ) (x : ι → ℝ) (l : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 < x i)
    (he : ∀ i, ∑ j, A i j * x j = l * x i)
    (v : ι → ℝ) (t : ℝ) (hv : ∃ i, v i ≠ 0)
    (ht : ∀ i, ∑ j, A i j * v j = t * v i) : |t| ≤ l := by
  classical
  obtain ⟨k,hk⟩ := hv
  let f := fun j => |v j| / x j
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ f ⟨k, mem_univ k⟩
  have hf : 0 < f i := lt_of_lt_of_le
    (div_pos (abs_pos.mpr hk) (hx k)) (hi k (mem_univ k))
  have hvi : 0 < |v i| := by
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (hx i).le)) hf
  have hj (j : ι) : |v j| ≤ f i * x j :=
    (div_le_iff₀ (hx j)).mp (hi j (mem_univ j))
  have h : |t| * |v i| ≤ l * |v i| := calc
    |t| * |v i| = |∑ j, A i j * v j| := by rw [ht, abs_mul]
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, f i * (A i j * x j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hn i j)]
      calc
        _ ≤ A i j * (f i * x j) := mul_le_mul_of_nonneg_left (hj j) (hn i j)
        _ = _ := by ring
    _ = l * |v i| := by
      rw [← Finset.mul_sum, he]
      dsimp [f]
      field_simp [ne_of_gt (hx i)]
  exact (mul_le_mul_iff_left₀ hvi).mp h
theorem zeroEntry (A : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (i j : ι) (h : ∑ k, A i k = 0) : A i j = 0 := by
  have hle := Finset.single_le_sum (f := A i) (fun k _ => hn i k) (mem_univ j)
  exact le_antisymm (h ▸ hle) (hn i j)
end SpectralSlice
#print axioms SpectralSlice.scaledRows
#print axioms SpectralSlice.eigenBound
#print axioms SpectralSlice.zeroEntry

namespace Reflected.Saddle
open Finset
noncomputable section
variable {n : ℕ}
def bil34 (A : M n) (v w : Vec n) := ∑ i, ∑ j, A i j * (v i * w j)
def mass (v : Vec n) := ∑ i, (v i)^2
theorem globalBound {A : M n} {y : Vec n} (hn : ∀ i j, 0 ≤ A i j)
    (hm : ∀ z ∈ Y n, F A z ≤ F A y) (v : Vec n) :
    bil34 A v v ≤ F A y * mass v := by
  classical
  let s := mass v
  have hs : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg _
  by_cases h0 : s = 0
  · have hv (i) : v i = 0 := by
      have h := single_le_sum (f:=fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
      change (v i)^2 ≤ s at h
      nlinarith
    simp [bil34,mass,hv]
  let w := fun i => |v i| / Real.sqrt s
  have hw : ∑ i, (w i)^2 = 1 := by
    simp only [w,div_pow,sq_abs,Real.sq_sqrt hs]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ h0
  obtain ⟨hu,eq⟩ := squareUnit A w (fun i => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hw
  have h := hm _ hu
  rw [eq] at h
  have e : (∑ i, ∑ j, A i j * (w i * w j)) * s = bil34 A (fun i => |v i|) (fun i => |v i|) := by
    simp only [bil34,sum_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp only [w,div_mul_div_comm,← sq,Real.sq_sqrt hs]
    field_simp
  calc
    _ ≤ bil34 A (fun i => |v i|) (fun i => |v i|) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (by rw [← abs_mul]; exact le_abs_self _) (hn i j)
    _ = _ := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h hs

theorem zeroRows {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n) (i j : Fin n) (h : d i = 0) :
    A i j = 0 ∧ A j i = 0 := by
  have e := SpectralSlice.zeroEntry A ha.1 i j ((ha.2.2 i).trans h)
  exact ⟨e,(ha.2.1 j i).trans e⟩
theorem allZero {A : M n} (ha : A ∈ K (fun _ => 0) n) : A = 0 :=
  funext fun i => funext fun j => (zeroRows ha i j rfl).1

theorem maximizeEigen {d : ℕ → ℝ} {A : M n} {y : Vec n} (hA : A ∈ K d n)
    (hy : y ∈ Y n) (hm : ∀ z ∈ Y n, F A z ≤ F A y) (i : Fin n) :
    ∑ j, A i j * Real.sqrt (y j) = F A y * Real.sqrt (y i) := by
  classical
  let x := fun j => Real.sqrt (y j)
  let l := F A y
  let b := (∑ j, A i j * x j) - l * x i
  let c := A i i - l
  have unit : mass x = 1 := (sqrtUnit hy).2
  have eq : bil34 A x x = l := rfl
  have test (t : ℝ) : 2*b*t+c*t^2 ≤ 0 := by
    let v := fun j => x j + (if j=i then t else 0)
    have hh := globalBound hA.1 hm v
    have eqm : mass v = mass x + 2*x i*t + t^2 := by
      simp [mass,v,add_sq,sum_add_distrib,mul_ite]
    have eqb : bil34 A v v = bil34 A x x + 2*t*(∑ j, A i j * x j) + A i i*t^2 := by
      simp only [bil34,v,add_mul,mul_add,sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul]
      simp [← mul_assoc, hA.2.1 _ i]
      ring_nf
      simp [sum_add_distrib,mul_sum]
      ring_nf
    rw [eqm,eqb,eq,unit] at hh
    change _ ≤ l * _ at hh
    dsimp [b,c]
    nlinarith only [hh]
  by_contra h
  have hb : b ≠ 0 := sub_ne_zero.mpr h
  let a := |c|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < 2*a+c := by dsimp [a]; linarith [neg_abs_le c,abs_nonneg c]
  have H := test (b/a)
  field_simp [ha.ne'] at H
  nlinarith only [H, mul_pos hc (sq_pos_of_ne_zero hb)]

theorem boundOfEigen {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n)
    {x : Vec n} (hp : ∀ i, 0 < x i) {l : ℝ}
    (he : ∀ i, ∑ j, A i j * x j = l*x i) (v : Vec n) : bil34 A v v ≤ l*mass v := by
  let r := fun i => v i / x i
  let b := fun i j => A i j * x i * x j
  have vr (i) : r i * x i = v i := div_mul_cancel₀ _ (hp i).ne'
  have row (i) : ∑ j, b i j = l * (x i)^2 := by
    simp only [b,mul_right_comm (A i _) (x i),← sum_mul,he]
    ring
  have bs (i j) : b i j = b j i := by dsimp [b]; rw [ha.2.1 i j]; ring
  have tot : ∑ i, ∑ j, b i j * (r i)^2 = l*mass v := by
    simp only [← sum_mul,row,mass,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← vr i]; ring
  have tot' : ∑ i, ∑ j, b i j * (r j)^2 = l*mass v := by
    rw [sum_comm]; convert tot using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [bs j i]
  have h : ∑ i, ∑ j, 2*(A i j*(v i*v j)) ≤
      ∑ i, ∑ j, (b i j*(r i)^2+b i j*(r j)^2) := by
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    have p := mul_nonneg (mul_nonneg (mul_nonneg (ha.1 i j) (hp i).le) (hp j).le)
      (sq_nonneg (r i-r j))
    dsimp only [b]
    rw [← vr i,← vr j]
    nlinarith only [p]
  simp only [sum_add_distrib,← mul_sum,tot,tot'] at h
  change 2*bil34 A v v ≤ _ at h
  linarith

theorem primal_iff_eigen [Nonempty (Fin n)] (mm : SionInput n)
    {d : ℕ → ℝ} (hd : ∀ i < n, 0 ≤ d i)
    {y : Vec n} (hy : dual d y) (pos : ∀ i, 0 < Real.sqrt (y i))
    {B : M n} (hb : primal d B) {A : M n} (ha : A ∈ K d n) :
    primal d A ↔ ∀ i, ∑ j, A i j * Real.sqrt (y j) = F B y * Real.sqrt (y i) := by
  obtain ⟨_,_,_,lowB⟩ := (pair mm d hd B y).mp ⟨hb,hy⟩
  constructor
  · intro opt
    obtain ⟨_,_,hi,lo⟩ := (pair mm d hd A y).mp ⟨opt,hy⟩
    rw [← le_antisymm (lo B hb.1) (lowB A ha)]
    exact maximizeEigen ha hy.1 hi
  · intro he
    refine ⟨ha,?_⟩
    intro C hc z hz
    refine ⟨y,hy.1,le_trans ?_ (lowB C hc)⟩
    have h := boundOfEigen ha pos he (fun i => Real.sqrt (z i))
    change F A z ≤ F B y * (∑ i, (Real.sqrt (z i))^2) at h
    simpa only [(sqrtUnit hz).2,mul_one] using h
theorem commonValue [Nonempty (Fin n)] (mm : SionInput n)
    {d : ℕ → ℝ} (hd : ∀ i < n, 0 ≤ d i) {y : Vec n} (hy : dual d y)
    (pos : ∀ i, 0 < Real.sqrt (y i)) :
    ∃ l : ℝ, ∀ A ∈ K d n, primal d A ↔
      ∀ i, ∑ j, A i j * Real.sqrt (y j) = l * Real.sqrt (y i) := by
  obtain ⟨B,hb,u,hu,h1,h2⟩ := saddle mm d hd
  have opt := ((pair mm d hd B u).mpr ⟨hb,hu,h1,h2⟩).1
  exact ⟨F B y,fun _ ha => primal_iff_eigen mm hd hy pos opt ha⟩
end
end Reflected.Saddle
#print axioms Reflected.Saddle.globalBound
#print axioms Reflected.Saddle.maximizeEigen
#print axioms Reflected.Saddle.boundOfEigen
#print axioms Reflected.Saddle.primal_iff_eigen
#print axioms Reflected.Saddle.commonValue
#print axioms Reflected.Saddle.zeroRows
#print axioms Reflected.Saddle.allZero

namespace Reflected.Saddle
open Finset
noncomputable section
variable {n : ℕ}
def action (A : M n) (x : Vec n) (i : Fin n) := ∑ j, A i j * x j
def absSpec (A : M n) : Set ℝ := {r | ∃ t : ℝ, ∃ v : Vec n,
    (∃ i, v i ≠ 0) ∧ (∀ i, action A v i = t*v i) ∧ r = |t|}
theorem supportCert {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n)
    {x : Vec n} {l : ℝ} (hl : 0 ≤ l) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x i = 0 → d i = 0) (hxne : ∃ i, x i ≠ 0)
    (he : ∀ i, action A x i = l*x i) :
    IsGreatest (absSpec A) l ∧ ∀ v, bil34 A v v ≤ l*mass v := by
  classical
  let p := fun i => if x i = 0 then 1 else x i
  let B : M n := fun i j => A i j + if i=j ∧ x i=0 then l else 0
  have hp (i) : 0 < p i := by
    by_cases h : x i = 0
    · simp [p,h]
    · simpa [p,h] using lt_of_le_of_ne (hx i) (Ne.symm h)
  have hdif (i j) : A i j * p j = A i j * x j := by
    by_cases hj : x j = 0
    · simp [p,hj,(zeroRows ha j i (hs j hj)).2]
    · simp [p,hj]
  have bn (i j) : 0 ≤ B i j := add_nonneg (ha.1 i j) (by split <;> positivity)
  have bs (i j) : B i j = B j i := by
    by_cases h : i=j
    · subst j; rfl
    · simp [B,h,Ne.symm h,ha.2.1 i j]
  have be (i) : ∑ j, B i j * p j = l*p i := by
    have eq : ∑ j, A i j * x j = l*x i := he i
    simp only [B,add_mul,sum_add_distrib,hdif,eq]
    by_cases h : x i = 0
    · simp only [h,and_true,mul_zero,zero_add,ite_mul,zero_mul]
      simp
    · simp [h,p]
  let d' := fun i : ℕ => if h : i<n then ∑ j, B ⟨i,h⟩ j else 0
  have hb : B ∈ K d' n := ⟨bn,bs,fun i => by simp [d',i.isLt]⟩
  have mono (v : Vec n) : bil34 A v v ≤ bil34 B v v := by
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    by_cases h : i=j
    · subst j
      dsimp [B]
      split
      · nlinarith only [mul_nonneg hl (sq_nonneg (v i))]
      · simp
    · simp [B,h]
  have bound (v : Vec n) := (mono v).trans (boundOfEigen hb hp be v)
  refine ⟨⟨⟨l,x,hxne,he,(abs_of_nonneg hl).symm⟩,?_⟩,bound⟩
  rintro r ⟨t,v,hv,ht,rfl⟩
  by_cases ht0 : t = 0
  · simpa [ht0] using hl
  apply SpectralSlice.eigenBound B p l bn hp be v t hv
  intro i
  have eq := ht i
  by_cases h : x i = 0
  · have zr (j) := (zeroRows ha i j (hs i h)).1
    simp [action,zr] at eq
    have vi : v i = 0 := eq.resolve_left ht0
    simp [B,zr,ite_mul,h,vi]
  · simpa [B,h,action] using eq
end
end Reflected.Saddle
#print axioms Reflected.Saddle.supportCert

namespace Reflected.Saddle
open Finset
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]
theorem classify34 (mm : SionInput n) {d : ℕ → ℝ} (hd : ∀ i < n, 0 ≤ d i)
    {y : Vec n} (hy : dual d y) (hs : ∀ i : Fin n, Real.sqrt (y i) = 0 → d i = 0) :
    ∃ l : ℝ, ∀ A ∈ K d n,
      (primal d A ↔ ∀ i, action A (fun j => Real.sqrt (y j)) i = l*Real.sqrt (y i)) ∧
      (primal d A → IsGreatest (absSpec A) l) := by
  obtain ⟨B,hb,u,hu,h1,h2⟩ := saddle mm d hd
  have opt := ((pair mm d hd B u).mpr ⟨hb,hu,h1,h2⟩).1
  obtain ⟨_,_,_,low⟩ := (pair mm d hd B y).mp ⟨opt,hy⟩
  let l := F B y
  have hl : 0 ≤ l := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hb.1 i j) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ne : ∃ i, Real.sqrt (y i) ≠ 0 := by
    by_contra! h
    have H := (sqrtUnit hy.1).2
    simp [h] at H
  refine ⟨l,?_⟩
  intro A ha
  have nec (op : primal d A) : ∀ i, action A (fun j => Real.sqrt (y j)) i = l*Real.sqrt (y i) := by
    obtain ⟨_,_,hi,lo⟩ := (pair mm d hd A y).mp ⟨op,hy⟩
    dsimp [l]
    rw [← le_antisymm (lo B hb) (low A ha)]
    exact maximizeEigen ha hy.1 hi
  refine ⟨⟨nec,?_⟩,fun op => (supportCert ha hl (fun _ => Real.sqrt_nonneg _) hs ne (nec op)).1⟩
  intro he
  refine ⟨ha,?_⟩
  intro C hc z hz
  refine ⟨y,hy.1,le_trans ?_ (low C hc)⟩
  have h := (supportCert ha hl (fun _ => Real.sqrt_nonneg _) hs ne he).2 (fun i => Real.sqrt (z i))
  change F A z ≤ l*(∑ i, (Real.sqrt (z i))^2) at h
  simpa only [(sqrtUnit hz).2,mul_one] using h
end
end Reflected.Saddle
#print axioms Reflected.Saddle.classify34
namespace Saddle20
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : V → V → ℝ} {x d : V → ℝ} {r : ℝ}
noncomputable section
theorem compare35 (h : marg A d) (opt : ∀ B, marg B d → cost A x ≤ cost B x)
    (hr : 0 < r) (eig : ∀ i, ∑ j, A i j*x j = r*x i) :
    ∀ i k, x k < x i → x i*d k ≤ x k*d i := by
  have compare (i k : V) (hi : x k < x i) : x i * d k ≤ x k * d i := by
    have row (j : V) : A i j * x j * d k ≤ A i j * (r * x k) := by
      rw [← h.2.1 k,← eig k,mul_sum,mul_sum]
      refine sum_le_sum ?_
      intro l _
      rcases (h.1 i j).eq_or_lt with z|u
      · simp [← z]
      rcases (h.1 k l).eq_or_lt with z|v
      · simp [← z]
      have w := mul_le_mul_of_nonneg_left (exchange h opt hi u v) (mul_pos u v).le
      linarith only [w]
    have a := sum_le_sum (s := univ) (fun j _ => row j)
    rw [← sum_mul,← sum_mul,eig,h.2.1] at a
    apply le_of_mul_le_mul_left _ hr
    linarith only [a]
  exact compare
end
end Saddle20

namespace Reflected.Saddle
open Finset
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]
theorem supported35 {d : ℕ → ℝ} (hd : ∀ i < n, 0 ≤ d i)
    {A : M n} {y : Vec n} (pa : primal d A) (dy : dual d y) :
    ∀ i : Fin n, Real.sqrt (y i) = 0 → d i = 0 := by
  obtain ⟨ha,hy,maxi,mini⟩ := (pairFull d hd A y).mp ⟨pa,dy⟩
  let x := fun j => Real.sqrt (y j)
  let r := F A y
  have eig := maximizeEigen ha hy maxi
  have col (j : Fin n) : ∑ i, A i j = d j := by
    simp_rw [fun i => ha.2.1 i j]; exact ha.2.2 j
  have hm : Saddle20.marg A (fun i : Fin n => d i) := ⟨ha.1,ha.2.2,col⟩
  have opt := Saddle20.symmMin (x:=x) (A:=A) (d:=fun i : Fin n => d i)
    (fun B hb sy => mini B ⟨hb.1,sy,hb.2.1⟩)
  intro k hz
  by_contra hn
  have dk := lt_of_le_of_ne (hd k k.isLt) (Ne.symm hn)
  have hr : 0 < r := by
    have b := globalBound ha.1 maxi (fun _ => 1)
    simp only [bil34,mul_one,ha.2.2] at b
    have dk' := single_le_sum (s:=univ) (f:=fun j : Fin n => d j)
      (fun j _ => hd j j.isLt) (mem_univ k)
    by_contra! h
    exact (not_lt_of_ge (b.trans (mul_nonpos_of_nonpos_of_nonneg h
      (sum_nonneg fun _ _ => sq_nonneg _)))) (dk.trans_le dk')
  have nz : ∃ i, 0 < x i := by
    by_contra! h
    have h0 (i) := le_antisymm (h i) (Real.sqrt_nonneg (y i))
    have u : ∑ i, (x i)^2 = 1 := (sqrtUnit hy).2
    simp [h0] at u
  obtain ⟨i,hi⟩ := nz
  have hzi : x k = 0 := hz
  have c := Saddle20.compare35 hm opt hr eig i k (hzi.trans_lt hi)
  rw [hzi,zero_mul] at c
  exact (mul_pos hi dk).not_ge c

def complexMods (A : M n) : Set ℝ := {a | ∃ t : ℂ, ∃ v : Fin n → ℂ,
    (∃ j, v j ≠ 0) ∧ (∀ i, ∑ j, (A i j : ℂ)*v j = t*v i) ∧ a = ‖t‖}
def radius35 (A : M n) := sSup (complexMods A)

theorem radiusAt {d : ℕ → ℝ} {A : M n} {y : Vec n} (ha : A ∈ K d n)
    (hy : y ∈ Y n) (hm : ∀ z ∈ Y n, F A z ≤ F A y) :
    IsGreatest (complexMods A) (F A y) := by
  let x := fun i => Real.sqrt (y i)
  have hx : ∃ i, x i ≠ 0 := by
    by_contra! h
    have u : ∑ i, (x i)^2 = 1 := (sqrtUnit hy).2
    simp [h] at u
  have hl : 0 ≤ F A y := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (ha.1 i j) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  constructor
  · obtain ⟨i,hi⟩ := hx
    refine ⟨(F A y : ℂ),fun j => (x j : ℂ),⟨i,by simpa using hi⟩,?_,?_⟩
    · intro i
      dsimp [x]
      exact_mod_cast maximizeEigen ha hy hm i
    · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  · rintro a ⟨t,v,⟨k,hk⟩,eig,rfl⟩
    let w := fun i => ‖v i‖
    have hw : 0 < mass w := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk))
      (single_le_sum (f:=fun j => (w j)^2) (fun j _ => sq_nonneg _) (mem_univ k))
    have row (i) : ‖t‖ * w i ≤ ∑ j, A i j * w j := calc
      _ = ‖∑ j, (A i j : ℂ)*v j‖ := by rw [eig,norm_mul]
      _ ≤ _ := (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => by
        simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.1 i j)])
    have h : ‖t‖ * mass w ≤ bil34 A w w := by
      simp only [mass,bil34,mul_sum]
      apply sum_le_sum; intro i _
      calc
        _ = w i * (‖t‖ * w i) := by ring
        _ ≤ w i * ∑ j, A i j * w j := mul_le_mul_of_nonneg_left (row i) (norm_nonneg _)
        _ = _ := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    exact (mul_le_mul_iff_left₀ hw).mp (h.trans (globalBound ha.1 hm w))

theorem attains35 (A : M n) : ∃ y ∈ Y n, ∀ z ∈ Y n, F A z ≤ F A y := by
  obtain ⟨y,hy,h⟩ := compactY.exists_isMaxOn existsY
    ((cont.comp (continuous_const.prodMk continuous_id) : Continuous (F A)).continuousOn)
  exact ⟨y,hy,fun _ hz => h hz⟩

theorem primalRadius35 {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n) :
    primal d A ↔ ∀ B ∈ K d n, radius35 A ≤ radius35 B := by
  obtain ⟨y,hy,ay⟩ := attains35 A
  have ea : radius35 A = F A y := (radiusAt ha hy ay).csSup_eq
  constructor
  · intro op B hb
    obtain ⟨z,hz,bz⟩ := attains35 B
    obtain ⟨u,hu,comp⟩ := op.2 B hb y hy
    exact ea.le.trans ((comp.trans (bz u hu)).trans_eq (radiusAt hb hz bz).csSup_eq.symm)
  · intro low
    refine ⟨ha,?_⟩
    intro B hb v hv
    obtain ⟨z,hz,bz⟩ := attains35 B
    exact ⟨z,hz,(ay v hv).trans (ea.ge.trans ((low B hb).trans_eq (radiusAt hb hz bz).csSup_eq))⟩

theorem finish35 {d : ℕ → ℝ} (hd : ∀ i < n, 0 ≤ d i)
    {y : Vec n} (dy : dual d y) :
    ∃ l : ℝ, IsLeast (radius35 '' (K d n)) l ∧ ∀ A ∈ K d n,
      radius35 A = l ↔ ∀ i, action A (fun j => Real.sqrt (y j)) i = l*Real.sqrt (y i) := by
  obtain ⟨B,hb,z,hz,h1,h2⟩ := saddleFull d hd
  have pb := ((pairFull d hd B z).mpr ⟨hb,hz,h1,h2⟩).1
  have pairY := (pairFull d hd B y).mp ⟨pb,dy⟩
  have hs := supported35 hd pb dy
  obtain ⟨l,h⟩ := classify34 (minimax n) hd dy hs
  have eb : radius35 B = F B y := (radiusAt hb dy.1 pairY.2.2.1).csSup_eq
  have eb' : F B y = l := by
    have u := (h B hb).1.mp pb
    have k := maximizeEigen hb dy.1 pairY.2.2.1
    by_contra ne
    have zero (i) : Real.sqrt (y i) = 0 := by
      have eq := (k i).symm.trans (u i)
      exact (mul_eq_mul_right_iff.mp eq).resolve_left ne
    have unit := (sqrtUnit dy.1).2
    simp [zero] at unit
  have val := eb.trans eb'
  have lo := (primalRadius35 hb).mp pb
  refine ⟨l,⟨⟨B,hb,val⟩,?_⟩,?_⟩
  · rintro _ ⟨A,ha,rfl⟩; exact val.ge.trans (lo A ha)
  · intro A ha
    rw [← (h A ha).1,primalRadius35 ha]
    exact ⟨fun eq C hc => eq.le.trans (val.ge.trans (lo C hc)),
      fun low => le_antisymm ((low B hb).trans val.le) (val.ge.trans (lo A ha))⟩
end
end Reflected.Saddle
#print axioms Reflected.Saddle.supported35
#print axioms Reflected.Saddle.radiusAt
#print axioms Reflected.Saddle.primalRadius35
#print axioms Reflected.Saddle.finish35
namespace Reflected.Saddle
open Finset Matrix
noncomputable section
variable {n : ℕ}
def cmat (A : M n) : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j : ℂ)
theorem spectrum35 (A : M n) (t : ℂ) :
    t ∈ spectrum ℂ (cmat A) ↔ ∃ v : Fin n → ℂ, (∃ i, v i ≠ 0) ∧
      ∀ i, ∑ j, (A i j : ℂ)*v j = t*v i := by
  classical
  let B := algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t - cmat A
  have ev (v : Fin n → ℂ) (i : Fin n) :
      B.mulVec v i = t*v i - ∑ j, (A i j : ℂ)*v j := by
    dsimp only [B]
    rw [Matrix.sub_mulVec,Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  rw [spectrum.mem_iff,← Matrix.mulVec_injective_iff_isUnit]
  change ¬Function.Injective B.mulVec ↔ _
  constructor
  · intro h
    obtain ⟨u,w,eq,ne⟩ := Function.not_injective_iff.mp h
    refine ⟨u-w,?_,?_⟩
    · by_contra! z
      apply ne
      funext i
      exact sub_eq_zero.mp (z i)
    · intro i
      have h0 := congrFun (Matrix.mulVec_sub B u w) i
      rw [eq,sub_self,Pi.zero_apply,ev] at h0
      exact (sub_eq_zero.mp h0).symm
  · rintro ⟨v,⟨i,hi⟩,h⟩ inj
    have e : B.mulVec v = B.mulVec 0 := by
      rw [Matrix.mulVec_zero]; funext j
      rw [ev,h,sub_self,Pi.zero_apply]
    exact hi (congrFun (inj e) i)
end
end Reflected.Saddle
#print axioms Reflected.Saddle.spectrum35

namespace Reflected.Saddle
open Finset
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]
theorem radiusFormula35 {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n) :
    (⨆ t ∈ spectrum ℂ (cmat A), (‖t‖₊ : ℝ≥0∞)) = ENNReal.ofReal (radius35 A) := by
  obtain ⟨y,hy,hm⟩ := attains35 A
  have gr := radiusAt ha hy hm
  have eq : radius35 A = F A y := gr.csSup_eq
  apply le_antisymm
  · apply iSup_le; intro t; apply iSup_le; intro ht
    obtain ⟨v,nz,ev⟩ := (spectrum35 A t).mp ht
    have b := gr.2 (show ‖t‖ ∈ complexMods A from ⟨t,v,nz,ev,rfl⟩)
    simpa only [eq,ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal b
  · obtain ⟨t,v,nz,ev,e⟩ := gr.1
    have ht := (spectrum35 A t).mpr ⟨v,nz,ev⟩
    rw [eq,e,ofReal_norm_eq_enorm]
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
theorem rayRadius35 {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n) :
    sSup (ray35 A) = radius35 A := by
  obtain ⟨y,hy,hm⟩ := attains35 A
  exact (max35 ha hy hm).csSup_eq.trans (radiusAt ha hy hm).csSup_eq.symm
theorem mirrorRadius35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 < d i)
    (ord : Monotone (fun i : Fin n => d i)) :
    IsLeast (radius35 '' K d n) (sSup (cone35 d n)) := by
  obtain ⟨A,ha,_,_,pa,_,_,ga,gc,_⟩ := attained35 d hd ord
  have e := (rayRadius35 ha).symm.trans (ga.csSup_eq.trans gc.csSup_eq.symm)
  refine ⟨⟨A,ha,e⟩,?_⟩
  rintro _ ⟨B,hb,rfl⟩
  exact e.ge.trans ((primalRadius35 ha).mp pa B hb)
theorem optimalMirror35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 < d i)
    (ord : Monotone (fun i : Fin n => d i)) {y : Vec n} (dy : dual d y) :
    ∀ A ∈ K d n, radius35 A = sSup (cone35 d n) ↔
      ∀ i, action A (fun j => Real.sqrt (y j)) i = sSup (cone35 d n)*Real.sqrt (y i) := by
  obtain ⟨l,least,h⟩ := finish35 (fun i hi => (hd i hi).le) dy
  rwa [← least.unique (mirrorRadius35 d hd ord)]
end
end Reflected.Saddle
#print axioms Reflected.Saddle.radiusFormula35
#print axioms Reflected.Saddle.mirrorRadius35
#print axioms Reflected.Saddle.optimalMirror35
