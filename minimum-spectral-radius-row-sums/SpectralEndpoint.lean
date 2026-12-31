import Spectral35
namespace Reflected.Saddle
open Finset
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]
theorem mirrorAll35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i)
    (ord : Monotone (fun i : Fin n => d i)) :
    IsLeast (radius35 '' K d n) (sSup (cone35 d n)) ∧
    IsGreatest (cone35 d n) (sSup (cone35 d n)) := by
  obtain ⟨A,ha,y,hy,ma,mi⟩ := saddleFull d hd
  have pa := ((pairFull d hd A y).mpr ⟨ha,hy,ma,mi⟩).1
  have eq : radius35 A = F A y := (radiusAt ha hy ma).csSup_eq
  let x := fun i => Real.sqrt (y i)
  have hx := (sqrtUnit hy).1
  have ga := max35 ha hy ma
  have col (j : Fin n) : ∑ i, A i j = d j := by
    simp_rw [fun i => ha.2.1 i j]; exact ha.2.2 j
  have marg : Saddle20.marg A (fun i : Fin n => d i) := ⟨ha.1,ha.2.2,col⟩
  have opt := Saddle20.symmMin (x:=x) (A:=A) (d:=fun i : Fin n => d i)
      (fun B hb sy => mi B ⟨hb.1,sy,hb.2.1⟩)
  have g : IsGreatest (cone35 d n) (F A y) := by
    constructor
    · by_cases nonz : ∃ i : Fin n, 0 < d i
      · obtain ⟨i,hi⟩ := nonz
        have hr : 0 < F A y := by
          have b := globalBound ha.1 ma (fun _ => 1)
          simp only [bil34,mul_one,ha.2.2] at b
          have hi' := single_le_sum (s:=univ) (f:=fun j : Fin n => d j)
            (fun j _ => hd j j.isLt) (mem_univ i)
          by_contra! h
          exact (not_lt_of_ge (b.trans (mul_nonpos_of_nonpos_of_nonneg h
            (sum_nonneg fun _ _ => sq_nonneg _)))) (hi.trans_le hi')
        have eig := maximizeEigen ha hy ma
        have mx : Monotone x := by
          intro k j hkj
          by_contra! bad
          have hh := Saddle20.compare35 marg opt hr eig k j bad
          by_cases h : d j = 0
          · have h0 : d k = 0 := le_antisymm ((ord hkj).trans_eq h) (hd _ k.isLt)
            have ek := eig k
            simp [fun i => (zeroRows ha k i h0).1] at ek
            have xk : x k = 0 := ek.resolve_left hr.ne'
            exact (not_lt_of_ge (hx j)) (bad.trans_eq xk)
          · have dp := lt_of_le_of_ne (hd j j.isLt) (Ne.symm h)
            exact (mul_lt_mul_of_pos_right bad dp).not_ge
              (hh.trans (mul_le_mul_of_nonneg_left (ord hkj) (hx j)))
        exact ⟨x,hx,mx,(sqrtUnit hy).2,le_antisymm (compare35 d hd ha x hx mx) (mi _ (mirrorK35 d hd))⟩
      · push_neg at nonz
        have dz (i : Fin n) := le_antisymm (nonz i) (hd i i.isLt)
        have a0 (i j : Fin n) := (zeroRows ha i j (dz i)).1
        have m0 (i j : Fin n) := (zeroRows (mirrorK35 d hd) i j (dz i)).1
        obtain ⟨_,_,u,hu,_,_,mono,_,_,_⟩ := attained35 (n:=n) (fun _ => 1)
          (fun _ _ => zero_lt_one) (fun _ _ _ => le_rfl)
        exact ⟨_,(sqrtUnit hu).1,mono,(sqrtUnit hu).2,by simp [Saddle20.cost,F,m0,a0]⟩
    · rintro _ ⟨v,hv,mv,unit,rfl⟩
      exact (compare35 d hd ha v hv mv).trans (ga.2 ⟨v,unit,rfl⟩)
  rw [g.csSup_eq]
  refine ⟨⟨⟨A,ha,eq⟩,?_⟩,g⟩
  rintro _ ⟨B,hb,rfl⟩
  exact eq.ge.trans ((primalRadius35 ha).mp pa B hb)

theorem allConeMax35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i)
    (ord : Monotone (fun i : Fin n => d i)) (x : Vec n) (hx : ∀ i, 0 ≤ x i)
    (mx : Monotone x) (unit : ∑ i, (x i)^2 = 1)
    (att : Saddle20.cost (mirror35 d n) x = sSup (cone35 d n)) :
    ∀ A ∈ K d n, radius35 A = sSup (cone35 d n) ↔
      ∀ i, action A x i = sSup (cone35 d n)*x i := by
  have least := (mirrorAll35 d hd ord).1
  obtain ⟨B,hb,val⟩ := least.1
  let y := fun i => (x i)^2
  have hy := (squareUnit B x hx unit).1
  have dy : dual d y := by
    refine ⟨hy,?_⟩
    intro z hz C hc
    obtain ⟨w,hw,ma⟩ := attains35 B
    have e : radius35 B = F B w := (radiusAt hb hw ma).csSup_eq
    refine ⟨B,hb,(ma z hz).trans ?_⟩
    rw [← e,val,← att]
    exact (compare35 d hd hc x hx mx).trans_eq ((squareUnit C x hx unit).2.symm)
  obtain ⟨l,le,h⟩ := finish35 hd dy
  have eq := le.unique least
  simpa only [eq,y,Real.sqrt_sq (hx _)] using h
end
end Reflected.Saddle
#print axioms Reflected.Saddle.mirrorAll35
#print axioms Reflected.Saddle.allConeMax35

namespace Reflected.Saddle
open Finset
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]
def stdFormula35 (A : M n) : ℝ≥0∞ := ⨆ t ∈ spectrum ℂ (cmat A), (‖t‖₊ : ℝ≥0∞)
theorem standardValue35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i)
    (ord : Monotone (fun i : Fin n => d i)) :
    IsLeast (stdFormula35 '' K d n) (ENNReal.ofReal (sSup (cone35 d n))) := by
  have least := (mirrorAll35 d hd ord).1
  obtain ⟨A,ha,eq⟩ := least.1
  refine ⟨⟨A,ha,(radiusFormula35 ha).trans (congrArg _ eq)⟩,?_⟩
  rintro _ ⟨B,hb,rfl⟩
  exact (ENNReal.ofReal_le_ofReal (least.2 ⟨B,hb,rfl⟩)).trans_eq (radiusFormula35 hb).symm
theorem standardClass35 (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i)
    (ord : Monotone (fun i : Fin n => d i)) (x : Vec n) (hx : ∀ i, 0 ≤ x i)
    (mx : Monotone x) (unit : ∑ i, (x i)^2=1)
    (att : Saddle20.cost (mirror35 d n) x = sSup (cone35 d n))
    (A : M n) (ha : A ∈ K d n) :
    stdFormula35 A = ENNReal.ofReal (sSup (cone35 d n)) ↔
    ∀ i, action A x i = sSup (cone35 d n)*x i := by
  have nn : 0 ≤ sSup (cone35 d n) := by
    rw [← att]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg ((mirrorK35 d hd).1 i j) (mul_nonneg (hx i) (hx j))
  have nnA := nn.trans ((mirrorAll35 d hd ord).1.2 ⟨A,ha,rfl⟩)
  rw [show stdFormula35 A = _ from radiusFormula35 ha, ← allConeMax35 d hd ord x hx mx unit att A ha]
  constructor
  · intro eq
    simpa only [ENNReal.toReal_ofReal nn,ENNReal.toReal_ofReal nnA] using congrArg ENNReal.toReal eq
  · exact congrArg _
end
end Reflected.Saddle
#print axioms Reflected.Saddle.standardValue35
#print axioms Reflected.Saddle.standardClass35
