import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace Reflected
noncomputable section
variable (d : ℕ → ℝ) (n : ℕ)
def S (i : ℕ) := ∑ j ∈ range i, d j
def P (i j : ℕ) := max 0 (S d i + S d j - S d n)
def T (i j : ℕ) := (P d n (i+1) (j+1) - P d n (i+1) j) -
                      (P d n i (j+1) - P d n i j)
theorem sym (i j : ℕ) : T d n i j = T d n j i := by
  have p (a b : ℕ) : P d n a b = P d n b a := by unfold P; rw [add_comm]
  unfold T
  rw [p (i+1) (j+1),p (i+1) j,p i (j+1),p i j]
  ring
theorem overlap {a b c e : ℝ} (ab : a ≤ b) (ce : c ≤ e) :
    (max 0 (b-c) - max 0 (b-e)) - (max 0 (a-c) - max 0 (a-e)) =
      max 0 (min b e - max a c) := by
  have aux (t : ℝ) : max 0 (t-c) - max 0 (t-e) = max 0 (min t e-c) := by
    rcases le_total t e with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr (ce.trans h)),
        max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr ce)]
      ring
  rw [aux,aux]
  rcases le_total a c with h|h
  · rw [max_eq_right h,min_eq_left (h.trans ce),max_eq_left (sub_nonpos.mpr h),sub_zero]
  rw [max_eq_left h]
  rcases le_total a e with he|he
  · have h' := le_min ab he
    rw [min_eq_left he,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (h.trans h')),
      max_eq_right (sub_nonneg.mpr h')]
    ring
  · rw [min_eq_right he,min_eq_right (he.trans ab),max_eq_left (sub_nonpos.mpr he),sub_self]

variable (hd : ∀ i < n, 0 ≤ d i)
include hd
lemma monoS {a b : ℕ} (h : a ≤ b) (hb : b ≤ n) : S d a ≤ S d b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i hi _ => hd i (lt_of_lt_of_le (mem_range.mp hi) hb))
theorem interval {i j : ℕ} (hi : i < n) (hj : j < n) :
    T d n i j = max 0 (min (S d (i+1)) (S d n - S d j) -
      max (S d i) (S d n - S d (j+1))) := by
  have eq (a b : ℕ) : P d n a b = max 0 (S d a - (S d n - S d b)) := by
    unfold P; congr 1; ring
  simp only [T,eq]
  exact overlap (monoS d n hd (Nat.le_succ i) hi)
    (sub_le_sub_left (monoS d n hd (Nat.le_succ j) hj) _)
theorem nonneg {i j : ℕ} (hi : i < n) (hj : j < n) : 0 ≤ T d n i j := by
  rw [interval d n hd hi hj]; exact le_max_left _ _
lemma ends {i : ℕ} (hi : i ≤ n) : P d n i 0 = 0 ∧ P d n i n = S d i := by
  have h := monoS d n hd hi le_rfl
  have p := monoS d n hd (Nat.zero_le i) hi
  have z : S d 0 = 0 := by simp [S]
  rw [z] at p
  unfold P
  rw [z,add_zero,max_eq_left (sub_nonpos.mpr h),add_sub_cancel_right,max_eq_right p]
  exact ⟨rfl,rfl⟩
theorem row {i : ℕ} (hi : i < n) : ∑ j ∈ range n, T d n i j = d i := by
  rw [← Nat.Ico_zero_eq_range]
  unfold T
  rw [sum_sub_distrib,sum_Ico_sub (P d n (i+1)) (Nat.zero_le n),
    sum_Ico_sub (P d n i) (Nat.zero_le n)]
  obtain ⟨a,b⟩ := ends d n hd (i:=i+1) hi
  obtain ⟨c,e⟩ := ends d n hd hi.le
  rw [a,b,c,e]; simp [S,sum_range_succ]

theorem tail {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∑ i ∈ Ico a n, ∑ j ∈ Ico b n, T d n i j) =
    max 0 ((∑ i ∈ Ico a n, d i) + (∑ j ∈ Ico b n, d j) - S d n) := by
  have inner (i : ℕ) : ∑ j ∈ Ico b n, T d n i j =
      (P d n (i+1) n - P d n (i+1) b) - (P d n i n - P d n i b) := by
    unfold T
    rw [sum_sub_distrib,sum_Ico_sub (P d n (i+1)) hb,sum_Ico_sub (P d n i) hb]
  simp only [inner]
  rw [sum_Ico_sub (fun i => P d n i n - P d n i b) ha,
      (ends d n hd le_rfl).2,(ends d n hd ha).2,
      show P d n n b = S d b by unfold P; rw [add_comm,add_sub_cancel_right]; simpa [P] using (ends d n hd hb).2,
      sum_Ico_eq_sub d ha,sum_Ico_eq_sub d hb]
  change S d n - S d b - (S d a - max 0 (S d a + S d b - S d n)) =
    max 0 (S d n - S d a + (S d n - S d b) - S d n)
  rcases le_total (S d a + S d b) (S d n) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (by linarith)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (by linarith)]; ring

variable (A : ℕ → ℕ → ℝ) (an : ∀ i < n, ∀ j < n, 0 ≤ A i j)
    (ar : ∀ i < n, ∑ j ∈ range n, A i j = d i)
    (ac : ∀ j < n, ∑ i ∈ range n, A i j = d j)
include an ar ac
theorem lower {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∑ i ∈ Ico a n, ∑ j ∈ Ico b n, T d n i j) ≤
      ∑ i ∈ Ico a n, ∑ j ∈ Ico b n, A i j := by
  rw [tail d n hd ha hb]
  apply max_le
  · exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
      an i (mem_Ico.mp hi).2 j (mem_Ico.mp hj).2
  have tot : (∑ i ∈ range n, ∑ j ∈ Ico b n, A i j) = ∑ j ∈ Ico b n, d j := by
    rw [sum_comm]; exact sum_congr rfl fun j hj => ac j (mem_Ico.mp hj).2
  have pre : (∑ i ∈ range a, ∑ j ∈ Ico b n, A i j) ≤ S d a := by
    apply sum_le_sum
    intro i hi
    have h := lt_of_lt_of_le (mem_range.mp hi) ha
    rw [← ar i h]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
      (fun j hj _ => an i h j (mem_range.mp hj))
  rw [sum_Ico_eq_sub (fun i => ∑ j ∈ Ico b n, A i j) ha,tot,sum_Ico_eq_sub d ha]
  unfold S at *
  linarith

omit hd an ar ac in
lemma expand1 (δ f : ℕ → ℝ) :
    (∑ i ∈ range n, (∑ a ∈ range (i+1), δ a) * f i) =
      ∑ a ∈ range n, δ a * ∑ i ∈ Ico a n, f i := by
  have aux (i) (hi : i ∈ range n) :
      (∑ a ∈ range (i+1), δ a) * f i =
        ∑ a ∈ range n, if a ≤ i then δ a * f i else 0 := by
    rw [sum_mul,← sum_filter]
    have eq : (range n).filter (fun a => a ≤ i) = range (i+1) := by
      ext a; simp; have h := mem_range.mp hi; omega
    rw [eq]
  rw [sum_congr rfl aux,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,mul_sum]
  have eq : (range n).filter (fun i => a ≤ i) = Ico a n := by ext i; simp [and_comm]
  rw [eq]

omit hd an ar ac in
lemma expand2 (δ : ℕ → ℝ) :
    (∑ i ∈ range n, (∑ a ∈ range (i+1), δ a) *
       ∑ j ∈ range n, (∑ b ∈ range (j+1), δ b) * A i j) =
    ∑ a ∈ range n, δ a * ∑ b ∈ range n, δ b *
      ∑ i ∈ Ico a n, ∑ j ∈ Ico b n, A i j := by
  rw [expand1]
  refine sum_congr rfl fun a _ => congrArg (δ a * ·) ?_
  simp only [expand1 n δ (A _)]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm

theorem sortedCost (x : ℕ → ℝ) (hx : 0 ≤ x 0)
    (hm : ∀ i < n, ∀ j < n, i ≤ j → x i ≤ x j) :
    (∑ i ∈ range n, x i * ∑ j ∈ range n, x j * T d n i j) ≤
      ∑ i ∈ range n, x i * ∑ j ∈ range n, x j * A i j := by
  let y := fun i : ℕ => if i = 0 then (0:ℝ) else x (i-1)
  let δ := fun i => y (i+1) - y i
  have de (i : ℕ) : x i = ∑ a ∈ range (i+1), δ a := by
    rw [← Nat.Ico_zero_eq_range,sum_Ico_sub y (Nat.zero_le _)]
    simp [y]
  have dp (i) (hi : i ∈ range n) : 0 ≤ δ i := by
    cases i with
    | zero => simpa [δ,y] using hx
    | succ i =>
      have h := mem_range.mp hi
      simpa [δ,y] using sub_nonneg.mpr (hm i (by omega) (i+1) h (by omega))
  simp only [de,expand2]
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (dp a ha)
  apply sum_le_sum
  intro b hb
  exact mul_le_mul_of_nonneg_left (lower d n hd A an ar ac
    (mem_range.mp ha).le (mem_range.mp hb).le) (dp b hb)
#print axioms sym
#print axioms interval
#print axioms nonneg
#print axioms row
#print axioms tail
#print axioms lower
#print axioms sortedCost
end
end Reflected
