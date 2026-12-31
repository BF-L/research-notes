import SmoothProbability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped BigOperators
namespace P6AllK
noncomputable section

def pmC (r : ℂ) (j : Nat) : ℂ := Complex.exp (-r)*r^j/j.factorial

def tailC (L : Nat) (r : ℂ) : ℂ := 1-∑ j∈Finset.range L,pmC r j

def capC (L : Nat) (g : Nat→ℝ) (r : ℂ) : ℂ :=
  (∑ j∈Finset.range L,pmC r j*(g j:ℂ))+tailC L r*(g L:ℂ)

def smoothWeightC (m : Nat) (z : ℂ) (a : Cell) : ℂ :=
  capC (2*m) (fun j=>lawWeight (atCount m j) a) ((m:ℂ)*z)

theorem pmC_ofReal (r : ℝ) (j : Nat) : pmC r j=(pm r j:ℂ) := by
  simp only [pmC,pm,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_natCast]

theorem tailC_ofReal (L : Nat) (r : ℝ) : tailC L r=(tailN L r:ℂ) := by
  unfold tailC tailN
  rw [← pm_partial,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum]
  simp only [pmC_ofReal]

theorem capC_ofReal (L : Nat) (g : Nat→ℝ) (r : ℝ) : capC L g r=(capExpect L g r:ℂ) := by
  unfold capC capExpect
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,pmC_ofReal,tailC_ofReal]

theorem smoothWeightC_ofReal (m : Nat) (x : ℝ) (hx : 0≤x) (a : Cell) :
    smoothWeightC m x a=(lawWeight (smoothLaw m x) a:ℂ) := by
  unfold smoothWeightC
  rw [smoothLaw_weight]
  have hr : (m:ℂ)*(x:ℂ)=((rate m x:ℝ):ℂ) := by
    unfold rate
    rw [max_eq_right hx,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [hr,capC_ofReal]

theorem pmC_entire (j : Nat) : Differentiable ℂ (fun r=>pmC r j) := by
  unfold pmC
  exact ((Complex.differentiable_exp.comp differentiable_id.neg).mul (differentiable_id.pow j)).div_const _

theorem tailC_entire (L : Nat) : Differentiable ℂ (tailC L) := by
  unfold tailC
  exact (differentiable_const (1:ℂ) : Differentiable ℂ (fun _ : ℂ=> (1:ℂ))).sub (Differentiable.sum (fun j _=>pmC_entire j))

theorem capC_entire (L : Nat) (g : Nat→ℝ) : Differentiable ℂ (capC L g) := by
  unfold capC
  exact (Differentiable.sum (fun j _=>(pmC_entire j).mul_const _)).add ((tailC_entire L).mul_const _)

theorem smoothWeightC_entire (m : Nat) (a : Cell) :
    Differentiable ℂ (fun z=>smoothWeightC m z a) := by
  unfold smoothWeightC
  exact (capC_entire _ _).comp (differentiable_id.const_mul _)

def fourSumC (f : Cell→ℂ) : ℂ :=
  f (false,false)+f (false,true)+f (true,true)+f (true,false)

def sumWordsC : Nat→(List Cell→ℂ)→ℂ
  | 0,f => f []
  | n+1,f => fourSumC (fun z => sumWordsC n (fun xs=>f (z::xs)))

theorem sumWordsC_ofReal (n : Nat) (f : List Cell→ℝ) :
    sumWordsC n (fun xs=>(f xs:ℂ))=(sumWords n f:ℂ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWordsC,sumWords,fourSumC,fourSum,ih,Complex.ofReal_add]

theorem sumWordsC_congr (n : Nat) (f g : List Cell→ℂ)
    (h : ∀ xs,xs.length=n→f xs=g xs) :
    sumWordsC n f=sumWordsC n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have H (z : Cell) := ih (fun xs=>f (z::xs)) (fun xs=>g (z::xs)) (fun xs hx=>h _ (by simp [hx]))
    simp only [sumWordsC,fourSumC,H]

theorem sumWordsC_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : Nat) (f : List Cell→E→ℂ) (h : ∀ xs,xs.length=n→Differentiable ℂ (f xs)) :
    Differentiable ℂ (fun v=>sumWordsC n (fun xs=>f xs v)) := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    have H (z : Cell) := ih (fun xs=>f (z::xs)) (fun xs hx=>h _ (by simp [hx]))
    simp only [sumWordsC,fourSumC]
    exact (((H _).add (H _)).add (H _)).add (H _)

theorem finset_prod_differentiable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι→E→ℂ) (h : ∀ i∈s,Differentiable ℂ (f i)) :
    Differentiable ℂ (fun v=>∏ i∈s,f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

def entireF (m n : Nat) (v : Fin n→ℂ) : ℂ :=
  sumWordsC n (fun zs=>
    (∏ i : Fin n,smoothWeightC m (v i) (coord zs i))*(numerator zs:ℂ))/(divisor n:ℂ)

theorem entireF_entire (m n : Nat) : Differentiable ℂ (entireF m n) := by
  unfold entireF
  simp_rw [div_eq_mul_inv]
  apply Differentiable.mul_const
  apply sumWordsC_differentiable
  intro zs _
  apply Differentiable.mul_const
  apply finset_prod_differentiable
  intro i _
  exact (smoothWeightC_entire m (coord zs i)).comp (differentiable_apply i)

theorem listWeight_grid_coord (n : Nat) (p : Fin n→Law) (zs : List Cell) (hz : zs.length=n) :
    listWeight (List.ofFn p) zs=∏ i : Fin n,lawWeight (p i) (coord zs i) := by
  subst n
  let z : Fin zs.length→Cell := fun i=>zs[i]
  have he : List.ofFn z=zs := List.ofFn_getElem zs
  have H := listWeight_ofFn p z
  rw [he] at H
  rw [H]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold coord z
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

theorem entireF_restrict (m n : Nat) (x : Fin n→ℝ) (hx : ∀ i,0≤x i) :
    entireF m n (fun i=>(x i:ℂ))=(smoothF m (List.ofFn x):ℂ) := by
  unfold entireF smoothF
  rw [smooth_numerator_form,List.length_ofFn,Complex.ofReal_div,← sumWordsC_ofReal]
  congr 1
  apply sumWordsC_congr
  intro zs hz
  simp only [smoothWeightC_ofReal m _ (hx _),Complex.ofReal_mul]
  rw [listWeight_grid_coord n (fun i=>smoothLaw m (x i)) zs hz]
  norm_cast

#print axioms pmC_ofReal
#print axioms tailC_ofReal
#print axioms capC_ofReal
#print axioms smoothWeightC_ofReal
#print axioms pmC_entire
#print axioms tailC_entire
#print axioms capC_entire
#print axioms smoothWeightC_entire
#print axioms sumWordsC_ofReal
#print axioms sumWordsC_congr
#print axioms sumWordsC_differentiable
#print axioms finset_prod_differentiable
#print axioms entireF_entire
#print axioms listWeight_grid_coord
#print axioms entireF_restrict
end
end P6AllK
