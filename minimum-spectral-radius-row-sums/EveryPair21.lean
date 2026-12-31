import Saddle
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saddle20
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def cost (A : V → V → ℝ) (x : V → ℝ) :=
  ∑ i, ∑ j, A i j * (x i * x j)
def marg (A : V → V → ℝ) (d : V → ℝ) :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = d i) ∧ (∀ j, ∑ i, A i j = d j)
def atom (i j : V) (e : ℝ) (a b : V) : ℝ :=
  if a = i then (if b = j then e else 0) else 0
variable {A : V → V → ℝ} {x d : V → ℝ} {r : ℝ}
theorem symmMin (h : ∀ B, marg B d → (∀ i j, B i j = B j i) →
    cost A x ≤ cost B x) (B : V → V → ℝ) (hb : marg B d) :
    cost A x ≤ cost B x := by
  have sum_div (f : V → ℝ) : (∑ i, f i) / 2 = ∑ i, f i / 2 := by
    simp only [div_eq_mul_inv,sum_mul]
  let C := fun i j => (B i j + B j i) / 2
  have row (i) : ∑ j, C i j = d i := by
    unfold C
    rw [← sum_div,sum_add_distrib,hb.2.1,hb.2.2]
    ring
  have sy (i j) : C i j = C j i := by unfold C; rw [add_comm]
  have col (i) : ∑ j, C j i = d i := by
    rw [sum_congr rfl (fun j _ => sy j i)]
    exact row i
  have nn (i j) : 0 ≤ C i j :=
    div_nonneg (add_nonneg (hb.1 i j) (hb.1 j i)) (by norm_num)
  have tr : (∑ i, ∑ j, B j i * (x i * x j)) = cost B x := by
    rw [sum_comm]
    unfold cost
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  refine (h C ⟨nn,row,col⟩ sy).trans_eq ?_
  change (∑ i, ∑ j, C i j * (x i * x j)) = cost B x
  simp only [C,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  rw [tr]
  unfold cost
  ring

theorem exchange (h : marg A d)
    (opt : ∀ B, marg B d → cost A x ≤ cost B x)
    {i k j l : V} (hi : x k < x i) (u : 0 < A i j) (v : 0 < A k l) :
    x j ≤ x l := by
  apply le_of_not_gt
  intro hj
  have ik : i ≠ k := fun e => hi.ne (congrArg x e.symm)
  have jl : j ≠ l := fun e => hj.ne (congrArg x e.symm)
  let e := min (A i j) (A k l)
  have ep : 0 < e := lt_min u v
  have eu : e ≤ A i j := min_le_left _ _
  have ev : e ≤ A k l := min_le_right _ _
  let B := fun a b => A a b - atom i j e a b - atom k l e a b +
      atom i l e a b + atom k j e a b
  have nn (a b : V) : 0 ≤ B a b := by
    have ha := h.1 a b
    simp only [B,atom]
    split_ifs <;> subst_vars <;> first | contradiction | linarith
  have row (a : V) : ∑ b, B a b = d a := by
    simp only [B,sum_add_distrib,sum_sub_distrib,h.2.1]
    by_cases ai : a = i <;> by_cases ak : a = k <;> simp [atom,ai,ak] <;> ring
  have col (b : V) : ∑ a, B a b = d b := by
    simp only [B,sum_add_distrib,sum_sub_distrib,h.2.2]
    simp [atom]
  have ca (a b : V) : cost (atom a b e) x = e * (x a * x b) := by
    simp [cost,atom,ite_mul]
  have diff : cost B x = cost A x - cost (atom i j e) x - cost (atom k l e) x +
      cost (atom i l e) x + cost (atom k j e) x := by
    simp only [cost,B,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  have ho := opt B ⟨nn,row,col⟩
  rw [diff,ca,ca,ca,ca] at ho
  linarith only [ho,mul_pos ep (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))]

theorem positive_order (h : marg A d)
    (opt : ∀ B, marg B d → cost A x ≤ cost B x)
    (hd : ∀ i, 0 < d i) (hr : 0 < r) (hx : ∀ i, 0 ≤ x i)
    (nz : ∃ i, 0 < x i) (eig : ∀ i, ∑ j, A i j * x j = r * x i) :
    (∀ i, 0 < x i) ∧ (∀ i k, x k < x i → d k < d i) := by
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
  constructor
  · intro k
    obtain ⟨i,hp⟩ := nz
    apply lt_of_not_ge
    intro hn
    have z := le_antisymm hn (hx k)
    have a := compare i k (hn.trans_lt hp)
    rw [z,zero_mul] at a
    exact (mul_pos hp (hd k)).not_ge a
  · intro i k hi
    apply lt_of_not_ge
    intro le
    exact (mul_lt_mul_of_pos_right hi (hd k)).not_ge
      ((compare i k hi).trans (mul_le_mul_of_nonneg_left le (hx k)))
theorem fromSaddle (h : marg A d)
    (opt : ∀ B, marg B d → (∀ i j, B i j = B j i) → cost A x ≤ cost B x)
    (hd : ∀ i, 0 < d i) (hr : 0 < r) (hx : ∀ i, 0 ≤ x i)
    (nz : ∃ i, 0 < x i) (eig : ∀ i, ∑ j, A i j * x j = r * x i) :
    (∀ i, 0 < x i) ∧ (∀ i k, x k < x i → d k < d i) :=
  positive_order h (symmMin opt) hd hr hx nz eig
#print axioms fromSaddle
#print axioms exchange
#print axioms positive_order
end
end Saddle20

namespace Reflected.Saddle
open Finset Saddle20
noncomputable section
variable {n : ℕ}
lemma rq (A : M n) (nn : ∀ i j, 0 ≤ A i j) (y : Vec n)
    (maxi : ∀ z ∈ Y n, F A z ≤ F A y) (v : Vec n) :
    cost A v ≤ F A y * ∑ i, v i ^ 2 := by
  let s := ∑ i, v i ^ 2
  by_cases h : 0 < s
  · let z := fun i => (v i)^2 * s⁻¹
    have hz : z ∈ Y n := by
      refine ⟨fun i => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr h.le), ?_⟩
      unfold z
      rw [← sum_mul]
      exact mul_inv_cancel₀ h.ne'
    apply le_trans _ (mul_le_mul_of_nonneg_right (maxi z hz) h.le)
    unfold cost F
    simp only [sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (nn i j)
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h.le)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (hz.1 i),Real.sq_sqrt (hz.1 j)]
    unfold z
    field_simp
    exact le_rfl
  · have zero (i : Fin n) : v i = 0 := by
      have t : (v i)^2 ≤ s := single_le_sum (f:=fun a => v a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      nlinarith
    simp [cost,zero]
def bil (A : M n) (x y : Vec n) := ∑ i, x i * ∑ j, A i j * y j
lemma bc (A : M n) (x : Vec n) : cost A x = bil A x x := by
  simp only [cost,bil,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma bs (A : M n) (sy : ∀ i j, A i j = A j i) (x y : Vec n) :
    bil A x y = bil A y x := by
  simp only [bil,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sy i j]
  ring

theorem everyPair21 [Nonempty (Fin n)] (mm : SionInput n)
    (d : ℕ → ℝ) (hd : ∀ i < n, 0 < d i) (A : M n) (y : Vec n)
    (pa : primal d A) (dy : dual d y) :
    let x := fun i => Real.sqrt (y i)
    0 < F A y ∧ (∀ i, ∑ j, A i j * x j = F A y * x i) ∧
    (∀ i, 0 < x i) ∧ (∀ i k, x k < x i → d k < d i) := by
  intro x
  obtain ⟨ha,hy,maxi,mini⟩ := (pair mm d (fun i h => (hd i h).le) A y).mp ⟨pa,dy⟩
  have hx : ∀ i, 0 ≤ x i := (sqrtUnit hy).1
  have unit : ∑ i, x i ^ 2 = 1 := (sqrtUnit hy).2
  have hr : 0 < F A y := by
    have t := rq A ha.1 y maxi (fun _ => 1)
    simp only [cost,one_mul,mul_one,one_pow,ha.2.2] at t
    by_contra! h
    exact (not_lt_of_ge (t.trans (mul_nonpos_of_nonpos_of_nonneg h
      (sum_nonneg fun _ _ => zero_le_one)))) (sum_pos (fun i _ => hd i i.isLt) univ_nonempty)
  have eig (i : Fin n) : ∑ j, A i j * x j = F A y * x i := by
    let b := ∑ j, A i j * x j
    let t := (b - F A y * x i) / F A y
    let v := fun j => x j + if j = i then t else 0
    have mass : ∑ j, v j ^ 2 = 1 + 2*x i*t+t^2 := by
      have p (j : Fin n) : v j ^ 2 = x j ^ 2 + if j = i then 2*x j*t+t^2 else 0 := by
        unfold v
        split_ifs <;> ring
      simp only [p,sum_add_distrib,unit]
      simp [add_assoc]
    have inc (w : Vec n) : bil A v w = bil A x w + t * ∑ j, A i j * w j := by
      simp [bil,v,add_mul,ite_mul,sum_add_distrib]
    have row : ∑ j, A i j * v j = b + A i i*t := by
      simp [b,v,mul_add,mul_ite,sum_add_distrib]
    have base : bil A x x = F A y := (bc A x).symm
    have p := rq A ha.1 y maxi v
    rw [mass,bc,inc,bs A ha.2.1 x v,inc,row,base] at p
    have ht : F A y * t = b - F A y * x i := mul_div_cancel₀ _ hr.ne'
    have u : 2*t*(b - F A y*x i) ≤ F A y*t^2 := by
      unfold b at *
      linarith only [p,mul_nonneg (ha.1 i i) (sq_nonneg t)]
    rw [← ht] at u
    have z : t = 0 := by
      by_contra h
      nlinarith only [u,mul_pos hr (sq_pos_of_ne_zero h)]
    rw [z,mul_zero] at ht
    exact sub_eq_zero.mp ht.symm
  refine ⟨hr,eig,?_⟩
  have nz : ∃ i, 0 < x i := by
    by_contra! h
    have z (i) := le_antisymm (h i) (hx i)
    simp [z] at unit
  have col (j : Fin n) : ∑ i, A i j = d j := by
    simp_rw [fun i => ha.2.1 i j]
    exact ha.2.2 j
  exact fromSaddle (A:=A) (d:=fun i : Fin n => d i) ⟨ha.1,ha.2.2,col⟩
    (fun B hb sy => mini B ⟨hb.1,sy,hb.2.1⟩) (fun i => hd i i.isLt) hr hx nz eig
#print axioms everyPair21
#check everyPair21
end
end Reflected.Saddle

