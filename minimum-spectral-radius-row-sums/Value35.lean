import Minimax34
import EveryPair21
open Finset Saddle20 Set
namespace Reflected.Saddle
noncomputable section
variable {n : ℕ}
def mirror35 (d : ℕ → ℝ) (n : ℕ) : M n := fun i j => T d n i j

lemma mirrorK35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i) : mirror35 d n ∈ K d n := by
  refine ⟨fun i j => nonneg d n hd i.isLt j.isLt,fun i j => sym d n i j,?_⟩
  intro i
  unfold mirror35
  rw [Fin.sum_univ_eq_sum_range (T d n i),row d n hd i.isLt]

lemma cost35 (x : ℕ → ℝ) (B : ℕ → ℕ → ℝ) :
    (∑ i ∈ range n, x i * ∑ j ∈ range n, x j * B i j) =
    cost (fun i j : Fin n => B i j) (fun i => x i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma compare35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i) {A : M n} (ha : A ∈ K d n)
    (x : Vec n) (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) :
    cost (mirror35 d n) x ≤ cost A x := by
  let B := fun i j : ℕ => if hi : i < n then if hj : j < n then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  let y := fun i : ℕ => if hi : i < n then x ⟨i,hi⟩ else 0
  have b (i j : Fin n) : B i j = A i j := by simp [B]
  have yy (i : Fin n) : y i = x i := by simp [y]
  have bn (i) (hi : i < n) (j) (hj : j < n) : 0 ≤ B i j := by
    simpa [B,hi,hj] using ha.1 ⟨i,hi⟩ ⟨j,hj⟩
  have br (i) (hi : i < n) : ∑ j ∈ range n, B i j = d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [B,hi] using ha.2.2 ⟨i,hi⟩
  have bc (j) (hj : j < n) : ∑ i ∈ range n, B i j = d j := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h := ha.2.2 ⟨j,hj⟩
    simp_rw [fun i => ha.2.1 ⟨j,hj⟩ i] at h
    simpa [B,hj] using h
  have yp : 0 ≤ y 0 := by unfold y; split; exact hx _; exact le_rfl
  have ym (i) (hi : i < n) (j) (hj : j < n) (h : i ≤ j) : y i ≤ y j := by
    simpa [y,hi,hj] using hm (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from h)
  have e := sortedCost d n hd B bn br bc y yp ym
  rw [cost35,cost35] at e
  simpa only [yy,b,mirror35] using e

def ray35 (A : M n) : Set ℝ := {r | ∃ x : Vec n, (∑ i, x i ^ 2) = 1 ∧ cost A x = r}
def cone35 (d : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ x : Vec n, (∀ i, 0 ≤ x i) ∧ Monotone x ∧
    (∑ i, x i ^ 2) = 1 ∧ cost (mirror35 d n) x = r}

lemma max35 {d : ℕ → ℝ} {A : M n} (ha : A ∈ K d n) {y : Vec n}
    (hy : y ∈ Y n) (ma : ∀ z ∈ Y n, F A z ≤ F A y) :
    IsGreatest (ray35 A) (F A y) := by
  refine ⟨⟨_,(sqrtUnit hy).2,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [hx,mul_one] using rq A ha.1 y ma x

variable [Nonempty (Fin n)]
theorem attained35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 < d i)
    (ord : Monotone (fun i : Fin n => d i)) :
    ∃ A ∈ K d n, ∃ y ∈ Y n, primal d A ∧ dual d y ∧
      Monotone (fun i => Real.sqrt (y i)) ∧
      IsGreatest (ray35 A) (F A y) ∧ IsGreatest (cone35 d n) (F A y) ∧
      IsLeast ((fun B => sSup (ray35 B)) '' K d n) (F A y) := by
  have nn : ∀ i < n, 0 ≤ d i := fun i hi => (hd i hi).le
  obtain ⟨A,ha,y,hy,ma,mi⟩ := saddleFull d nn
  obtain ⟨pa,dy⟩ := (pairFull d nn A y).mpr ⟨ha,hy,ma,mi⟩
  have so := (everyPair21 (minimax n) d hd A y pa dy).2.2.2
  let x := fun i => Real.sqrt (y i)
  have mx : Monotone x := fun i j h => le_of_not_gt (fun hg => (ord h).not_gt (so i j hg))
  have ga := max35 ha hy ma
  refine ⟨A,ha,y,hy,pa,dy,mx,ga,?_,?_⟩
  · refine ⟨⟨x,(sqrtUnit hy).1,mx,(sqrtUnit hy).2,
       le_antisymm (compare35 d nn ha x (sqrtUnit hy).1 mx) (mi _ (mirrorK35 d nn))⟩,?_⟩
    rintro _ ⟨v,hv,mv,unit,rfl⟩
    exact (compare35 d nn ha v hv mv).trans (ga.2 ⟨v,unit,rfl⟩)
  · refine ⟨⟨A,ha,ga.csSup_eq⟩,?_⟩
    rintro _ ⟨B,hb,rfl⟩
    have c : Continuous (F B) := cont.comp ((continuous_const (y := B)).prodMk continuous_id)
    obtain ⟨z,hz,mz⟩ := compactY.exists_isMaxOn existsY c.continuousOn
    change F A y ≤ sSup (ray35 B)
    rw [(max35 hb hz (fun _ h => mz h)).csSup_eq]
    exact (mi _ hb).trans (mz hy)

theorem value35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 < d i)
    (ord : Monotone (fun i : Fin n => d i)) :
    sInf ((fun A => sSup (ray35 A)) '' K d n) = sSup (cone35 d n) := by
  obtain ⟨_,_,_,_,_,_,_,_,g,l⟩ := attained35 d hd ord
  exact l.csInf_eq.trans g.csSup_eq.symm
#print axioms compare35
#print axioms attained35
#print axioms value35
#check value35
end
end Reflected.Saddle
