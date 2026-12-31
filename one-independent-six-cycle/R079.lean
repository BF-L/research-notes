import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace R079
noncomputable section
open Finset
abbrev Edge := Fin 6
abbrev State := Edge → Bool
abbrev Law := List (ℝ × State)
def E (D : Law) (f : State → ℝ) : ℝ := (D.map fun p => p.1 * f p.2).sum
def X (i : Edge) (s : State) : ℝ := (s i).toNat
def M (B : Finset Edge) (s : State) : ℝ := ∏ i ∈ B, X i s
def disj (B C : Finset Edge) : Prop := ∀ i ∈ B, ∀ j ∈ C, i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i
structure Legal (D : Law) (q : ℝ) : Prop where
  pos : ∀ p ∈ D, 0 ≤ p.1
  mass : E D (fun _ => 1) = 1
  marginal : ∀ i, E D (X i) ≤ q
  indep : ∀ B C : Finset Edge, disj B C → E D (M (B ∪ C)) = E D (M B) * E D (M C)
variable {D : Law}
lemma addE (g h : State → ℝ) : E D (fun s => g s + h s) = E D g + E D h := by
  induction D with
  | nil => simp [E]
  | cons p l ih => simp only [E,List.map_cons,List.sum_cons] at *; rw [ih]; ring
lemma mulE (r : ℝ) (g : State → ℝ) : E D (fun s => r * g s) = r * E D g := by
  induction D with
  | nil => simp [E]
  | cons p l ih => simp only [E,List.map_cons,List.sum_cons] at *; rw [ih]; ring
lemma subE (g h : State → ℝ) : E D (fun s => g s - h s) = E D g - E D h := by
  induction D with
  | nil => simp [E]
  | cons p l ih => simp only [E,List.map_cons,List.sum_cons] at *; rw [ih]; ring
lemma monoE (g h : State → ℝ) (pos : ∀ p ∈ D, 0 ≤ p.1) (le : ∀ s, g s ≤ h s) : E D g ≤ E D h := by
  induction D with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [E,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (le _) (pos p (by simp))) (ih fun q hq => pos q (by simp [hq]))
lemma zeroE : E D (fun _ => 0) = 0 := by simp [E]
lemma X_nonneg (i : Edge) (s : State) : 0 ≤ X i s := by unfold X; exact Nat.cast_nonneg _
lemma X_le_one (i : Edge) (s : State) : X i s ≤ 1 := by unfold X; cases s i <;> norm_num
lemma M_single (i : Edge) : M {i} = X i := by funext s; simp [M]
lemma M_empty : M ∅ = fun _ => 1 := by funext s; simp [M]
lemma M_pos (B : Finset Edge) (s : State) : 0 ≤ M B s := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [M]
  | insert i B hi ih => simpa [M,Finset.prod_insert,hi] using mul_nonneg (X_nonneg i s) ih

-- Finite state statistics: integer and real copies, with exact cast transfer.
def Z (i : Edge) (s : State) : ℤ := (s i).toNat
def FZ (s : State) : ℤ := if (s 0).toNat+(s 1).toNat+(s 2).toNat+(s 3).toNat+(s 4).toNat+(s 5).toNat ≤ 1 then 1 else 0
def F (s : State) : ℝ := FZ s
def NZ (s : State) : ℤ := Z 0 s + Z 1 s + Z 2 s + Z 3 s + Z 4 s + Z 5 s
def N (s : State) : ℝ := M {0} s + M {1} s + M {2} s + M {3} s + M {4} s + M {5} s
lemma cast_N (s : State) : (NZ s : ℝ) = N s := by
  simp (disch := decide) [NZ,N,Z,M,X,Finset.prod_insert ] <;> ring
def AZ (s : State) : ℤ := Z 0 s*Z 1 s + Z 1 s*Z 2 s + Z 2 s*Z 3 s + Z 3 s*Z 4 s + Z 4 s*Z 5 s + Z 5 s*Z 0 s
def A (s : State) : ℝ := M {0,1} s + M {1,2} s + M {2,3} s + M {3,4} s + M {4,5} s + M {5,0} s
lemma cast_A (s : State) : (AZ s : ℝ) = A s := by
  simp (disch := decide) [AZ,A,Z,M,X,Finset.prod_insert ] <;> ring
def D2Z (s : State) : ℤ := Z 0 s*Z 2 s + Z 1 s*Z 3 s + Z 2 s*Z 4 s + Z 3 s*Z 5 s + Z 4 s*Z 0 s + Z 5 s*Z 1 s
def D2 (s : State) : ℝ := M {0,2} s + M {1,3} s + M {2,4} s + M {3,5} s + M {4,0} s + M {5,1} s
lemma cast_D2 (s : State) : (D2Z s : ℝ) = D2 s := by
  simp (disch := decide) [D2Z,D2,Z,M,X,Finset.prod_insert ] <;> ring
def OZ (s : State) : ℤ := Z 0 s*Z 3 s + Z 1 s*Z 4 s + Z 2 s*Z 5 s
def O (s : State) : ℝ := M {0,3} s + M {1,4} s + M {2,5} s
lemma cast_O (s : State) : (OZ s : ℝ) = O s := by
  simp (disch := decide) [OZ,O,Z,M,X,Finset.prod_insert ] <;> ring
def UZ (s : State) : ℤ := Z 0 s*Z 2 s*Z 4 s + Z 1 s*Z 3 s*Z 5 s
def U (s : State) : ℝ := M {0,2,4} s + M {1,3,5} s
lemma cast_U (s : State) : (UZ s : ℝ) = U s := by
  simp (disch := decide) [UZ,U,Z,M,X,Finset.prod_insert ] <;> ring
def TZ (s : State) : ℤ := Z 0 s*Z 1 s*Z 3 s + Z 0 s*Z 1 s*Z 4 s + Z 1 s*Z 2 s*Z 4 s + Z 1 s*Z 2 s*Z 5 s + Z 2 s*Z 3 s*Z 5 s + Z 2 s*Z 3 s*Z 0 s + Z 3 s*Z 4 s*Z 0 s + Z 3 s*Z 4 s*Z 1 s + Z 4 s*Z 5 s*Z 1 s + Z 4 s*Z 5 s*Z 2 s + Z 5 s*Z 0 s*Z 2 s + Z 5 s*Z 0 s*Z 3 s
def T (s : State) : ℝ := M {0,1,3} s + M {0,1,4} s + M {1,2,4} s + M {1,2,5} s + M {2,3,5} s + M {2,3,0} s + M {3,4,0} s + M {3,4,1} s + M {4,5,1} s + M {4,5,2} s + M {5,0,2} s + M {5,0,3} s
lemma cast_T (s : State) : (TZ s : ℝ) = T s := by
  simp (disch := decide) [TZ,T,Z,M,X,Finset.prod_insert ] <;> ring
def GZ (s : State) : ℤ := Z 0 s*Z 1 s*Z 2 s + Z 1 s*Z 2 s*Z 3 s + Z 2 s*Z 3 s*Z 4 s + Z 3 s*Z 4 s*Z 5 s + Z 4 s*Z 5 s*Z 0 s + Z 5 s*Z 0 s*Z 1 s
def G (s : State) : ℝ := M {0,1,2} s + M {1,2,3} s + M {2,3,4} s + M {3,4,5} s + M {4,5,0} s + M {5,0,1} s
lemma cast_G (s : State) : (GZ s : ℝ) = G s := by
  simp (disch := decide) [GZ,G,Z,M,X,Finset.prod_insert ] <;> ring
def LZ (s : State) : ℤ := Z 0 s*Z 1 s*Z 2 s*Z 4 s + Z 1 s*Z 2 s*Z 3 s*Z 5 s + Z 2 s*Z 3 s*Z 4 s*Z 0 s + Z 3 s*Z 4 s*Z 5 s*Z 1 s + Z 4 s*Z 5 s*Z 0 s*Z 2 s + Z 5 s*Z 0 s*Z 1 s*Z 3 s
def L (s : State) : ℝ := M {0,1,2,4} s + M {1,2,3,5} s + M {2,3,4,0} s + M {3,4,5,1} s + M {4,5,0,2} s + M {5,0,1,3} s
lemma cast_L (s : State) : (LZ s : ℝ) = L s := by
  simp (disch := decide) [LZ,L,Z,M,X,Finset.prod_insert ] <;> ring
def RZ (s : State) : ℤ := Z 0 s*Z 1 s*Z 3 s*Z 4 s + Z 1 s*Z 2 s*Z 4 s*Z 5 s + Z 2 s*Z 3 s*Z 5 s*Z 0 s
def R (s : State) : ℝ := M {0,1,3,4} s + M {1,2,4,5} s + M {2,3,5,0} s
lemma cast_R (s : State) : (RZ s : ℝ) = R s := by
  simp (disch := decide) [RZ,R,Z,M,X,Finset.prod_insert ] <;> ring

def bZ (s : State) : ℤ := 2*TZ s - AZ s
def gZ (s : State) : ℤ := 4*LZ s - GZ s
def b (s : State) : ℝ := 2*T s - A s
def g (s : State) : ℝ := 4*L s - G s
lemma cert1Z : ∀ s : State, 2*FZ s ≥ 2-2*(D2Z s+OZ s)+4*UZ s+2*bZ s-gZ s-6*RZ s := by decide +kernel
lemma cert2Z : ∀ s : State, 96*FZ s ≥ 96-62*NZ s+28*(D2Z s+OZ s)+6*UZ s-7*bZ s-6*gZ s+21*AZ s+40*RZ s := by decide +kernel
lemma cast_b (s : State) : (bZ s : ℝ) = b s := by push_cast; simp [bZ,b,cast_T,cast_A]
lemma cast_g (s : State) : (gZ s : ℝ) = g s := by push_cast; simp [gZ,g,cast_L,cast_G]
lemma cert1 (s : State) : 2*F s ≥ 2-2*(D2 s+O s)+4*U s+2*b s-g s-6*R s := by
  have h : (2*FZ s : ℤ) ≥ _ := cert1Z s
  have hc : ((2*FZ s : ℤ) : ℝ) ≥ ((2-2*(D2Z s+OZ s)+4*UZ s+2*bZ s-gZ s-6*RZ s : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hc
  simpa [F,cast_D2,cast_O,cast_U,cast_b,cast_g,cast_R] using hc
lemma cert2 (s : State) : 96*F s ≥ 96-62*N s+28*(D2 s+O s)+6*U s-7*b s-6*g s+21*A s+40*R s := by
  have h := cert2Z s
  have hc : ((96*FZ s : ℤ) : ℝ) ≥ ((96-62*NZ s+28*(D2Z s+OZ s)+6*UZ s-7*bZ s-6*gZ s+21*AZ s+40*RZ s : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hc
  simpa [F,cast_N,cast_D2,cast_O,cast_U,cast_b,cast_g,cast_A,cast_R] using hc
lemma E_M_nonneg (h : Legal D q) (B : Finset Edge) : 0 ≤ E D (M B) := by
  rw [← zeroE]
  exact monoE _ _ h.pos (M_pos B)
lemma constE (h : Legal D q) (c : ℝ) : E D (fun _ => c) = c := by
  have h1 := mulE (D := D) c (fun _ => 1)
  simpa [h.mass] using h1
lemma momentN (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D N = 6*q := by
  change E D (fun s => M {0} s + M {1} s + M {2} s + M {3} s + M {4} s + M {5} s) = _
  simp only [addE,M_single,hm] <;> ring
lemma momentD (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (fun s => D2 s+O s) = 9*q^2 := by
  have p0 : E D (M {0,2}) = E D (M {0}) * E D (M {2}) := by
    have hh := h.indep {0} {2} (by unfold disj; decide +kernel)
    rw [show ({0} : Finset Edge) ∪ {2} = {0,2} by decide +kernel] at hh
    exact hh
  have p1 : E D (M {1,3}) = E D (M {1}) * E D (M {3}) := by
    have hh := h.indep {1} {3} (by unfold disj; decide +kernel)
    rw [show ({1} : Finset Edge) ∪ {3} = {1,3} by decide +kernel] at hh
    exact hh
  have p2 : E D (M {2,4}) = E D (M {2}) * E D (M {4}) := by
    have hh := h.indep {2} {4} (by unfold disj; decide +kernel)
    rw [show ({2} : Finset Edge) ∪ {4} = {2,4} by decide +kernel] at hh
    exact hh
  have p3 : E D (M {3,5}) = E D (M {3}) * E D (M {5}) := by
    have hh := h.indep {3} {5} (by unfold disj; decide +kernel)
    rw [show ({3} : Finset Edge) ∪ {5} = {3,5} by decide +kernel] at hh
    exact hh
  have p4 : E D (M {4,0}) = E D (M {4}) * E D (M {0}) := by
    have hh := h.indep {4} {0} (by unfold disj; decide +kernel)
    rw [show ({4} : Finset Edge) ∪ {0} = {4,0} by decide +kernel] at hh
    exact hh
  have p5 : E D (M {5,1}) = E D (M {5}) * E D (M {1}) := by
    have hh := h.indep {5} {1} (by unfold disj; decide +kernel)
    rw [show ({5} : Finset Edge) ∪ {1} = {5,1} by decide +kernel] at hh
    exact hh
  have p6 : E D (M {0,3}) = E D (M {0}) * E D (M {3}) := by
    have hh := h.indep {0} {3} (by unfold disj; decide +kernel)
    rw [show ({0} : Finset Edge) ∪ {3} = {0,3} by decide +kernel] at hh
    exact hh
  have p7 : E D (M {1,4}) = E D (M {1}) * E D (M {4}) := by
    have hh := h.indep {1} {4} (by unfold disj; decide +kernel)
    rw [show ({1} : Finset Edge) ∪ {4} = {1,4} by decide +kernel] at hh
    exact hh
  have p8 : E D (M {2,5}) = E D (M {2}) * E D (M {5}) := by
    have hh := h.indep {2} {5} (by unfold disj; decide +kernel)
    rw [show ({2} : Finset Edge) ∪ {5} = {2,5} by decide +kernel] at hh
    exact hh
  simp only [D2,O,addE,p0,p1,p2,p3,p4,p5,p6,p7,p8,M_single,hm] <;> ring
lemma momentU (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D U = 2*q^3 := by
  have p0 : E D (M {0,2}) = E D (M {0}) * E D (M {2}) := by
    have hh := h.indep {0} {2} (by unfold disj; decide +kernel)
    rw [show ({0} : Finset Edge) ∪ {2} = {0,2} by decide +kernel] at hh
    exact hh
  have t0 : E D (M {0,2,4}) = E D (M {0,2}) * E D (M {4}) := by
    have hh := h.indep {0,2} {4} (by unfold disj; decide +kernel)
    rw [show ({0,2} : Finset Edge) ∪ {4} = {0,2,4} by decide +kernel] at hh
    exact hh
  have p1 : E D (M {1,3}) = E D (M {1}) * E D (M {3}) := by
    have hh := h.indep {1} {3} (by unfold disj; decide +kernel)
    rw [show ({1} : Finset Edge) ∪ {3} = {1,3} by decide +kernel] at hh
    exact hh
  have t1 : E D (M {1,3,5}) = E D (M {1,3}) * E D (M {5}) := by
    have hh := h.indep {1,3} {5} (by unfold disj; decide +kernel)
    rw [show ({1,3} : Finset Edge) ∪ {5} = {1,3,5} by decide +kernel] at hh
    exact hh
  change E D (fun s => M {0,2,4} s + M {1,3,5} s) = _
  simp only [U,addE,p0,t0,p1,t1,M_single,hm] <;> ring
lemma momentT (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D T = 2*q*E D A := by
  have p03 : E D (M {0,1,3}) = E D (M {0,1}) * E D (M {3}) := by
    have hh := h.indep {0,1} {3} (by unfold disj; decide +kernel)
    rw [show ({0,1} : Finset Edge) ∪ {3} = {0,1,3} by decide +kernel] at hh
    exact hh
  have p04 : E D (M {0,1,4}) = E D (M {0,1}) * E D (M {4}) := by
    have hh := h.indep {0,1} {4} (by unfold disj; decide +kernel)
    rw [show ({0,1} : Finset Edge) ∪ {4} = {0,1,4} by decide +kernel] at hh
    exact hh
  have p13 : E D (M {1,2,4}) = E D (M {1,2}) * E D (M {4}) := by
    have hh := h.indep {1,2} {4} (by unfold disj; decide +kernel)
    rw [show ({1,2} : Finset Edge) ∪ {4} = {1,2,4} by decide +kernel] at hh
    exact hh
  have p14 : E D (M {1,2,5}) = E D (M {1,2}) * E D (M {5}) := by
    have hh := h.indep {1,2} {5} (by unfold disj; decide +kernel)
    rw [show ({1,2} : Finset Edge) ∪ {5} = {1,2,5} by decide +kernel] at hh
    exact hh
  have p23 : E D (M {2,3,5}) = E D (M {2,3}) * E D (M {5}) := by
    have hh := h.indep {2,3} {5} (by unfold disj; decide +kernel)
    rw [show ({2,3} : Finset Edge) ∪ {5} = {2,3,5} by decide +kernel] at hh
    exact hh
  have p24 : E D (M {2,3,0}) = E D (M {2,3}) * E D (M {0}) := by
    have hh := h.indep {2,3} {0} (by unfold disj; decide +kernel)
    rw [show ({2,3} : Finset Edge) ∪ {0} = {2,3,0} by decide +kernel] at hh
    exact hh
  have p33 : E D (M {3,4,0}) = E D (M {3,4}) * E D (M {0}) := by
    have hh := h.indep {3,4} {0} (by unfold disj; decide +kernel)
    rw [show ({3,4} : Finset Edge) ∪ {0} = {3,4,0} by decide +kernel] at hh
    exact hh
  have p34 : E D (M {3,4,1}) = E D (M {3,4}) * E D (M {1}) := by
    have hh := h.indep {3,4} {1} (by unfold disj; decide +kernel)
    rw [show ({3,4} : Finset Edge) ∪ {1} = {3,4,1} by decide +kernel] at hh
    exact hh
  have p43 : E D (M {4,5,1}) = E D (M {4,5}) * E D (M {1}) := by
    have hh := h.indep {4,5} {1} (by unfold disj; decide +kernel)
    rw [show ({4,5} : Finset Edge) ∪ {1} = {4,5,1} by decide +kernel] at hh
    exact hh
  have p44 : E D (M {4,5,2}) = E D (M {4,5}) * E D (M {2}) := by
    have hh := h.indep {4,5} {2} (by unfold disj; decide +kernel)
    rw [show ({4,5} : Finset Edge) ∪ {2} = {4,5,2} by decide +kernel] at hh
    exact hh
  have p53 : E D (M {5,0,2}) = E D (M {5,0}) * E D (M {2}) := by
    have hh := h.indep {5,0} {2} (by unfold disj; decide +kernel)
    rw [show ({5,0} : Finset Edge) ∪ {2} = {5,0,2} by decide +kernel] at hh
    exact hh
  have p54 : E D (M {5,0,3}) = E D (M {5,0}) * E D (M {3}) := by
    have hh := h.indep {5,0} {3} (by unfold disj; decide +kernel)
    rw [show ({5,0} : Finset Edge) ∪ {3} = {5,0,3} by decide +kernel] at hh
    exact hh
  change E D (fun s => M {0,1,3} s + M {0,1,4} s + M {1,2,4} s + M {1,2,5} s + M {2,3,5} s + M {2,3,0} s + M {3,4,0} s + M {3,4,1} s + M {4,5,1} s + M {4,5,2} s + M {5,0,2} s + M {5,0,3} s) = 2*q*E D (fun s => M {0,1} s + M {1,2} s + M {2,3} s + M {3,4} s + M {4,5} s + M {5,0} s)
  simp only [T,A,addE,p03,p04,p13,p14,p23,p24,p33,p34,p43,p44,p53,p54,M_single,hm] <;> ring
lemma momentL (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D L = 1*q*E D G := by
  have p04 : E D (M {0,1,2,4}) = E D (M {0,1,2}) * E D (M {4}) := by
    have hh := h.indep {0,1,2} {4} (by unfold disj; decide +kernel)
    rw [show ({0,1,2} : Finset Edge) ∪ {4} = {0,1,2,4} by decide +kernel] at hh
    exact hh
  have p14 : E D (M {1,2,3,5}) = E D (M {1,2,3}) * E D (M {5}) := by
    have hh := h.indep {1,2,3} {5} (by unfold disj; decide +kernel)
    rw [show ({1,2,3} : Finset Edge) ∪ {5} = {1,2,3,5} by decide +kernel] at hh
    exact hh
  have p24 : E D (M {2,3,4,0}) = E D (M {2,3,4}) * E D (M {0}) := by
    have hh := h.indep {2,3,4} {0} (by unfold disj; decide +kernel)
    rw [show ({2,3,4} : Finset Edge) ∪ {0} = {2,3,4,0} by decide +kernel] at hh
    exact hh
  have p34 : E D (M {3,4,5,1}) = E D (M {3,4,5}) * E D (M {1}) := by
    have hh := h.indep {3,4,5} {1} (by unfold disj; decide +kernel)
    rw [show ({3,4,5} : Finset Edge) ∪ {1} = {3,4,5,1} by decide +kernel] at hh
    exact hh
  have p44 : E D (M {4,5,0,2}) = E D (M {4,5,0}) * E D (M {2}) := by
    have hh := h.indep {4,5,0} {2} (by unfold disj; decide +kernel)
    rw [show ({4,5,0} : Finset Edge) ∪ {2} = {4,5,0,2} by decide +kernel] at hh
    exact hh
  have p54 : E D (M {5,0,1,3}) = E D (M {5,0,1}) * E D (M {3}) := by
    have hh := h.indep {5,0,1} {3} (by unfold disj; decide +kernel)
    rw [show ({5,0,1} : Finset Edge) ∪ {3} = {5,0,1,3} by decide +kernel] at hh
    exact hh
  change E D (fun s => M {0,1,2,4} s + M {1,2,3,5} s + M {2,3,4,0} s + M {3,4,5,1} s + M {4,5,0,2} s + M {5,0,1,3} s) = 1*q*E D (fun s => M {0,1,2} s + M {1,2,3} s + M {2,3,4} s + M {3,4,5} s + M {4,5,0} s + M {5,0,1} s)
  simp only [L,G,addE,p04,p14,p24,p34,p44,p54,M_single,hm] <;> ring
lemma momentR (h : Legal D q) : E D R = E D (M {0,1})*E D (M {3,4}) + E D (M {1,2})*E D (M {4,5}) + E D (M {2,3})*E D (M {5,0}) := by
  have p0 : E D (M {0,1,3,4}) = E D (M {0,1}) * E D (M {3,4}) := by
    have hh := h.indep {0,1} {3,4} (by unfold disj; decide +kernel)
    rw [show ({0,1} : Finset Edge) ∪ {3,4} = {0,1,3,4} by decide +kernel] at hh
    exact hh
  have p1 : E D (M {1,2,4,5}) = E D (M {1,2}) * E D (M {4,5}) := by
    have hh := h.indep {1,2} {4,5} (by unfold disj; decide +kernel)
    rw [show ({1,2} : Finset Edge) ∪ {4,5} = {1,2,4,5} by decide +kernel] at hh
    exact hh
  have p2 : E D (M {2,3,5,0}) = E D (M {2,3}) * E D (M {5,0}) := by
    have hh := h.indep {2,3} {5,0} (by unfold disj; decide +kernel)
    rw [show ({2,3} : Finset Edge) ∪ {5,0} = {2,3,5,0} by decide +kernel] at hh
    exact hh
  change E D (fun s => M {0,1,3,4} s + M {1,2,4,5} s + M {2,3,5,0} s) = _
  simp only [R,addE,p0,p1,p2]


lemma momentA : E D A = E D (M {0,1})+E D (M {1,2})+E D (M {2,3})+E D (M {3,4})+E D (M {4,5})+E D (M {5,0}) := by
  change E D (fun s => M {0,1} s+M {1,2} s+M {2,3} s+M {3,4} s+M {4,5} s+M {5,0} s) = _
  simp only [addE]
lemma Gnonneg (h : Legal D q) : 0 ≤ E D G := by
  rw [← zeroE]
  apply monoE _ _ h.pos
  intro s
  unfold G
  linarith [M_pos {0,1,2} s, M_pos {1,2,3} s, M_pos {2,3,4} s, M_pos {3,4,5} s, M_pos {4,5,0} s, M_pos {5,0,1} s]
lemma Anonneg (h : Legal D q) : 0 ≤ E D A := by
  rw [← zeroE]
  apply monoE _ _ h.pos
  intro s
  unfold A
  linarith [M_pos {0,1} s, M_pos {1,2} s, M_pos {2,3} s, M_pos {3,4} s, M_pos {4,5} s, M_pos {5,0} s]
lemma momentb (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D b = (4*q-1)*E D A := by
  change E D (fun s => 2*T s-A s) = _
  simp only [subE,mulE,momentT h hm]
  ring
lemma momentg (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D g = (4*q-1)*E D G := by
  change E D (fun s => 4*L s-G s) = _
  simp only [subE,mulE,momentL h hm]
  ring
lemma expect1 (h : Legal D (1/4-d)) (hm : ∀ i, E D (X i) = 1/4-d) (hd : 0 ≤ d) :
    E D F ≥ 1-9*(1/4-d)^2+4*(1/4-d)^3-4*d*E D A-3*E D R := by
  have h1 := monoE (fun s => 2-2*(D2 s+O s)+4*U s+2*b s-g s-6*R s)
    (fun s => 2*F s) h.pos cert1
  simp only [addE,subE,mulE,constE h,momentD h hm,momentU h hm,momentb h hm,momentg h hm] at h1
  nlinarith [mul_nonneg hd (Gnonneg h)]
lemma expect2 (h : Legal D (1/4-d)) (hm : ∀ i, E D (X i) = 1/4-d) (hd : 0 ≤ d) :
    E D F ≥ 1-31*(1/4-d)/8+21*(1/4-d)^2/8+(1/4-d)^3/8+7*E D A/32+5*E D R/12 := by
  have h2 := monoE (fun s => 96-62*N s+28*(D2 s+O s)+6*U s-7*b s-6*g s+21*A s+40*R s)
    (fun s => 96*F s) h.pos cert2
  simp only [addE,subE,mulE,constE h,momentN h hm,momentD h hm,momentU h hm,momentb h hm,momentg h hm] at h2
  nlinarith [mul_nonneg hd (Gnonneg h),mul_nonneg hd (Anonneg h)]
lemma local0 (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (M {0,1}) - E D (M {1,2}) ≤ q-q^2 ∧ E D (M {1,2}) - E D (M {0,1}) ≤ q-q^2 := by
  have hh := h.indep {0} {2} (by unfold disj; decide +kernel)
  rw [show ({0} : Finset Edge) ∪ {2} = {0,2} by decide +kernel, M_single,M_single,hm,hm] at hh
  have h1 := monoE (fun s => M {0,2} s) (fun s => M {1,2} s+X 0 s-M {0,1} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 0 <;> cases s 1 <;> cases s 2 <;> norm_num)
  have h2 := monoE (fun s => M {0,2} s) (fun s => M {0,1} s+X 2 s-M {1,2} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 0 <;> cases s 1 <;> cases s 2 <;> norm_num)
  simp only [addE,subE,hm,hh] at h1 h2
  constructor <;> nlinarith
lemma local1 (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (M {1,2}) - E D (M {2,3}) ≤ q-q^2 ∧ E D (M {2,3}) - E D (M {1,2}) ≤ q-q^2 := by
  have hh := h.indep {1} {3} (by unfold disj; decide +kernel)
  rw [show ({1} : Finset Edge) ∪ {3} = {1,3} by decide +kernel, M_single,M_single,hm,hm] at hh
  have h1 := monoE (fun s => M {1,3} s) (fun s => M {2,3} s+X 1 s-M {1,2} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num)
  have h2 := monoE (fun s => M {1,3} s) (fun s => M {1,2} s+X 3 s-M {2,3} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num)
  simp only [addE,subE,hm,hh] at h1 h2
  constructor <;> nlinarith
lemma local2 (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (M {2,3}) - E D (M {3,4}) ≤ q-q^2 ∧ E D (M {3,4}) - E D (M {2,3}) ≤ q-q^2 := by
  have hh := h.indep {2} {4} (by unfold disj; decide +kernel)
  rw [show ({2} : Finset Edge) ∪ {4} = {2,4} by decide +kernel, M_single,M_single,hm,hm] at hh
  have h1 := monoE (fun s => M {2,4} s) (fun s => M {3,4} s+X 2 s-M {2,3} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 2 <;> cases s 3 <;> cases s 4 <;> norm_num)
  have h2 := monoE (fun s => M {2,4} s) (fun s => M {2,3} s+X 4 s-M {3,4} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 2 <;> cases s 3 <;> cases s 4 <;> norm_num)
  simp only [addE,subE,hm,hh] at h1 h2
  constructor <;> nlinarith
lemma local3 (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (M {3,4}) - E D (M {4,5}) ≤ q-q^2 ∧ E D (M {4,5}) - E D (M {3,4}) ≤ q-q^2 := by
  have hh := h.indep {3} {5} (by unfold disj; decide +kernel)
  rw [show ({3} : Finset Edge) ∪ {5} = {3,5} by decide +kernel, M_single,M_single,hm,hm] at hh
  have h1 := monoE (fun s => M {3,5} s) (fun s => M {4,5} s+X 3 s-M {3,4} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 3 <;> cases s 4 <;> cases s 5 <;> norm_num)
  have h2 := monoE (fun s => M {3,5} s) (fun s => M {3,4} s+X 5 s-M {4,5} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 3 <;> cases s 4 <;> cases s 5 <;> norm_num)
  simp only [addE,subE,hm,hh] at h1 h2
  constructor <;> nlinarith
lemma local4 (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (M {4,5}) - E D (M {5,0}) ≤ q-q^2 ∧ E D (M {5,0}) - E D (M {4,5}) ≤ q-q^2 := by
  have hh := h.indep {4} {0} (by unfold disj; decide +kernel)
  rw [show ({4} : Finset Edge) ∪ {0} = {4,0} by decide +kernel, M_single,M_single,hm,hm] at hh
  have h1 := monoE (fun s => M {4,0} s) (fun s => M {5,0} s+X 4 s-M {4,5} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 4 <;> cases s 5 <;> cases s 0 <;> norm_num)
  have h2 := monoE (fun s => M {4,0} s) (fun s => M {4,5} s+X 0 s-M {5,0} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 4 <;> cases s 5 <;> cases s 0 <;> norm_num)
  simp only [addE,subE,hm,hh] at h1 h2
  constructor <;> nlinarith
lemma local5 (h : Legal D q) (hm : ∀ i, E D (X i) = q) : E D (M {5,0}) - E D (M {0,1}) ≤ q-q^2 ∧ E D (M {0,1}) - E D (M {5,0}) ≤ q-q^2 := by
  have hh := h.indep {5} {1} (by unfold disj; decide +kernel)
  rw [show ({5} : Finset Edge) ∪ {1} = {5,1} by decide +kernel, M_single,M_single,hm,hm] at hh
  have h1 := monoE (fun s => M {5,1} s) (fun s => M {0,1} s+X 5 s-M {5,0} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 5 <;> cases s 0 <;> cases s 1 <;> norm_num)
  have h2 := monoE (fun s => M {5,1} s) (fun s => M {5,0} s+X 1 s-M {0,1} s) h.pos (by
    intro s; simp (disch := decide) [M,X,Finset.prod_insert]; cases s 5 <;> cases s 0 <;> cases s 1 <;> norm_num)
  simp only [addE,subE,hm,hh] at h1 h2
  constructor <;> nlinarith

lemma spread_ordered (x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) (hzx : z-x ≤ 3/8) :
    3*(x*x+y*y+z*z)-(x+y+z)^2 ≤ 9/32 := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)
  have h' := mul_nonneg (show 0 ≤ 3/8-(z-x) by linarith) (show 0 ≤ 3/8+(z-x) by linarith)
  nlinarith
lemma spread (x y z : ℝ) (hxy : x-y ≤ 3/8) (hyx : y-x ≤ 3/8) (hyz : y-z ≤ 3/8)
    (hzy : z-y ≤ 3/8) (hzx : z-x ≤ 3/8) (hxz : x-z ≤ 3/8) :
    3*(x*x+y*y+z*z)-(x+y+z)^2 ≤ 9/32 := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2
  · exact spread_ordered x y z h1 h2 hzx
  · rcases le_total x z with h3 | h3
    · nlinarith [spread_ordered x z y h3 h2 hyx]
    · nlinarith [spread_ordered z x y h3 h1 hyz]
  · rcases le_total x z with h3 | h3
    · nlinarith [spread_ordered y x z h1 h3 hzy]
    · nlinarith [spread_ordered y z x h2 h3 hxy]
  · nlinarith [spread_ordered z y x h2 h1 hxz]
lemma variance (h : Legal D q) (hm : ∀ i, E D (X i) = q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1/4) :
    4*E D R ≤ (E D A)^2/3+3/32 := by
  let a0 := E D (M {0,1})
  let a1 := E D (M {1,2})
  let a2 := E D (M {2,3})
  let a3 := E D (M {3,4})
  let a4 := E D (M {4,5})
  let a5 := E D (M {5,0})
  have d0 := local0 h hm
  have d1 := local1 h hm
  have d2 := local2 h hm
  have d3 := local3 h hm
  have d4 := local4 h hm
  have d5 := local5 h hm
  change a0-a1 ≤ q-q^2 ∧ a1-a0 ≤ q-q^2 at d0
  change a1-a2 ≤ q-q^2 ∧ a2-a1 ≤ q-q^2 at d1
  change a2-a3 ≤ q-q^2 ∧ a3-a2 ≤ q-q^2 at d2
  change a3-a4 ≤ q-q^2 ∧ a4-a3 ≤ q-q^2 at d3
  change a4-a5 ≤ q-q^2 ∧ a5-a4 ≤ q-q^2 at d4
  change a5-a0 ≤ q-q^2 ∧ a0-a5 ≤ q-q^2 at d5
  have hq : q-q^2 ≤ 3/16 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4-q by linarith) (show 0 ≤ 3/4-q by linarith)]
  have hs := spread (a0+a3) (a1+a4) (a2+a5)
    (by linarith [d0.1,d3.1]) (by linarith [d0.2,d3.2]) (by linarith [d1.1,d4.1])
    (by linarith [d1.2,d4.2]) (by linarith [d2.1,d5.1]) (by linarith [d2.2,d5.2])
  have ha := momentA (D := D)
  have hr := momentR h
  change E D A = a0+a1+a2+a3+a4+a5 at ha
  change E D R = a0*a3+a1*a4+a2*a5 at hr
  rw [ha,hr]
  nlinarith [sq_nonneg (a0-a3),sq_nonneg (a1-a4),sq_nonneg (a2-a5)]
lemma scalar1 (d a r F : ℝ)
    (hd : 0 ≤ d) (hdmax : d ≤ 1/100) (ha : 0 ≤ a)
    (hr : 4*r ≤ a^2/3+3/32)
    (h1 : F ≥ 1-9*(1/4-d)^2+4*(1/4-d)^3-4*d*a-3*r)
    (h2 : F ≥ 1-31*(1/4-d)/8+21*(1/4-d)^2/8+(1/4-d)^3/8+7*a/32+5*r/12) :
    F ≥ 691/2000+34/25*d+7/100000 := by
  have hdd := mul_nonneg hd (show 0 ≤ 1/100-d by linarith)
  have hdd' := mul_nonneg (sq_nonneg d) (show 0 ≤ 1/100-d by linarith)
  have hconst1 : 1-9*(1/4-d)^2+4*(1/4-d)^3 ≥ 1/2+92/25*d := by nlinarith
  have hconst2 : 1-31*(1/4-d)/8+21*(1/4-d)^2/8+(1/4-d)^3/8 ≥ 101/512+2*d := by nlinarith
  have h1' : F ≥ 1/2+92/25*d-4*d*a-3*r := by linarith
  have h2' : F ≥ 101/512+2*d+7*a/32+5*r/12 := by linarith
  rcases le_total a (29/50) with hal | hah
  · have ha2 : a^2 ≤ (29/50 : ℝ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 29/50-a by linarith) (show 0 ≤ 29/50+a by linarith)]
    nlinarith [mul_nonneg hd (show 0 ≤ 29/50-a by linarith)]
  · have hs := mul_nonneg (show 0 ≤ a-29/50 by linarith) (show 0 ≤ 63/8-20*d by linarith)
    nlinarith [hs]
theorem equalMarginalBound (h : Legal D (1/4-d)) (hm : ∀ i, E D (X i) = 1/4-d)
    (hd : 0 ≤ d) (hdmax : d ≤ 1/100) : E D F ≥ 691/2000+34/25*d+7/100000 := by
  apply scalar1 d (E D A) (E D R) (E D F) hd hdmax (Anonneg h) (variance h hm (by linarith) (by linarith))
    (expect1 h hm hd) (expect2 h hm hd)


def force (e : Edge) (s : State) : State := fun j => if j=e then true else s j
def scaleMap (D : Law) (t : ℝ) (f : State → State) : Law := D.map (fun p => (t*p.1,f p.2))
def mix (D : Law) (t : ℝ) (e : Edge) : Law := scaleMap D (1-t) id ++ scaleMap D t (force e)
lemma E_append (D D' : Law) (f : State → ℝ) : E (D++D') f = E D f + E D' f := by simp [E]
lemma E_scaleMap (D : Law) (t : ℝ) (f : State → State) (g : State → ℝ) :
    E (scaleMap D t f) g = t * E D (fun s => g (f s)) := by
  induction D with
  | nil => simp [E,scaleMap]
  | cons p l ih =>
    simp only [E,scaleMap,List.map_cons,List.sum_cons,List.map_map,Function.comp_apply] at *
    rw [← List.map_map] at ih
    simp only [List.map_map] at ih
    rw [ih]
    ring
lemma E_mix (D : Law) (t : ℝ) (e : Edge) (g : State → ℝ) :
    E (mix D t e) g = (1-t)*E D g+t*E D (fun s => g (force e s)) := by
  unfold mix
  rw [E_append,E_scaleMap,E_scaleMap]
  rfl
lemma force_M_not (s : State) (e : Edge) (B : Finset Edge) (h : e ∉ B) :
    M B (force e s) = M B s := by
  unfold M
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ e := by intro he; subst i; exact h hi
  simp [force,X,hne]
lemma force_M_mem (s : State) (e : Edge) (B : Finset Edge) (h : e ∈ B) :
    M B (force e s) = M (B.erase e) s := by
  have hprod := Finset.prod_erase_mul B (fun i => X i (force e s)) h
  have hs : X e (force e s) = 1 := by simp [X,force]
  simp only [hs,mul_one] at hprod
  change M (B.erase e) (force e s) = M B (force e s) at hprod
  rw [← hprod, force_M_not _ _ _ (Finset.notMem_erase _ _)]
lemma mixMoment (D : Law) (t : ℝ) (e : Edge) (B : Finset Edge) :
    E (mix D t e) (M B) =
    if e ∈ B then (1-t)*E D (M B)+t*E D (M (B.erase e)) else E D (M B) := by
  rw [E_mix]
  by_cases he : e ∈ B
  · rw [if_pos he,show (fun s => M B (force e s)) = M (B.erase e) from funext (fun s => force_M_mem s e B he)]
  · rw [if_neg he,show (fun s => M B (force e s)) = M B from funext (fun s => force_M_not s e B he)]
    ring
lemma mix_pos (h : Legal D q) (ht : 0 ≤ t) (ht' : t ≤ 1) (e : Edge) :
    ∀ p ∈ mix D t e, 0 ≤ p.1 := by
  intro p hp
  simp only [mix,List.mem_append,scaleMap,List.mem_map] at hp
  rcases hp with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · exact mul_nonneg (by linarith) (h.pos z hz)
  · exact mul_nonneg ht (h.pos z hz)
lemma mix_mass (h : Legal D q) (t : ℝ) (e : Edge) : E (mix D t e) (fun _ => 1) = 1 := by
  rw [E_mix,h.mass]
  ring
lemma disj_sub (B C B' C' : Finset Edge) (h : disj B C) (hB : B' ⊆ B) (hC : C' ⊆ C) :
    disj B' C' := by intro i hi j hj; exact h i (hB hi) j (hC hj)
lemma mix_indep (h : Legal D q) (t : ℝ) (e : Edge) (B C : Finset Edge) (hd : disj B C) :
    E (mix D t e) (M (B ∪ C)) = E (mix D t e) (M B) * E (mix D t e) (M C) := by
  have h0 := h.indep B C hd
  rw [mixMoment,mixMoment,mixMoment]
  by_cases hb : e ∈ B
  · have hc : e ∉ C := by intro hc; exact (hd e hb e hc).1 rfl
    have hbc : e ∈ B ∪ C := Finset.mem_union_left C hb
    rw [if_pos hbc,if_pos hb,if_neg hc,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hc,h0,
      h.indep (B.erase e) C (disj_sub B C _ _ hd (Finset.erase_subset _ _) (fun _ hx => hx))]
    ring
  · by_cases hc : e ∈ C
    · have hbc : e ∈ B ∪ C := Finset.mem_union_right B hc
      rw [if_pos hbc,if_neg hb,if_pos hc,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hb,h0,
        h.indep B (C.erase e) (disj_sub B C _ _ hd (fun _ hx => hx) (Finset.erase_subset _ _))]
      ring
    · have hbc : e ∉ B ∪ C := by simp [hb,hc]
      rw [if_neg hbc,if_neg hb,if_neg hc,h0]
lemma mix_single_other (D : Law) (t : ℝ) (e i : Edge) (hne : i ≠ e) :
    E (mix D t e) (X i) = E D (X i) := by
  rw [← M_single,mixMoment]
  simp [Ne.symm hne]
lemma mix_single_self (h : Legal D q) (t : ℝ) (e : Edge) :
    E (mix D t e) (X e) = (1-t)*E D (X e)+t := by
  rw [← M_single,mixMoment]
  simp [M_empty,h.mass]
lemma force_F_le (s : State) (e : Edge) : F (force e s) ≤ F s := by
  have hb (i : Edge) : (s i).toNat ≤ (force e s i).toNat := by
    by_cases hi : i=e
    · subst i; simp [force]; cases s e <;> decide
    · simp [force,hi]
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hb 0) (hb 1)) (hb 2)) (hb 3)) (hb 4)) (hb 5)
  unfold F FZ
  split <;> split <;> norm_num at *
  omega
lemma mix_F (h : Legal D q) (ht : 0 ≤ t) (e : Edge) : E (mix D t e) F ≤ E D F := by
  have h' := monoE (fun s => F (force e s)) F h.pos (fun s => force_F_le s e)
  rw [E_mix]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h')]
lemma adjust (h : Legal D q) (hq : q < 1) (e : Edge) :
    ∃ D' : Law, Legal D' q ∧ E D' F ≤ E D F ∧ E D' (X e) = q ∧
      ∀ i, i ≠ e → E D' (X i) = E D (X i) := by
  let m := E D (X e)
  have hm : m ≤ q := h.marginal e
  have hd : 0 < 1-m := by linarith
  let t := (q-m)/(1-m)
  have ht : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hd)
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have heq : t*(1-m) = q-m := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_gt hd)
  have he : E (mix D t e) (X e) = q := by
    rw [mix_single_self h]
    change (1-t)*m+t = q
    nlinarith
  refine ⟨mix D t e,⟨mix_pos h ht ht' e,mix_mass h t e,?_,mix_indep h t e⟩,mix_F h ht e,he,?_⟩
  · intro i
    by_cases hi : i=e
    · subst i; exact he.le
    · rw [mix_single_other D t e i hi]; exact h.marginal i
  · intro i hi
    exact mix_single_other D t e i hi
lemma normalizeList (l : List Edge) (D : Law) (h : Legal D q) (hq : q < 1) :
    ∃ D' : Law, Legal D' q ∧ E D' F ≤ E D F ∧ (∀ i ∈ l, E D' (X i) = q) := by
  induction l generalizing D with
  | nil => exact ⟨D,h,le_rfl,by simp⟩
  | cons e es ih =>
    obtain ⟨D',h',hF,hEq⟩ := ih D h
    obtain ⟨D'',h'',hF',he,hother⟩ := adjust h' hq e
    refine ⟨D'',h'',hF'.trans hF,?_⟩
    intro i hi
    by_cases hne : i=e
    · subst i; exact he
    · rw [hother i hne]
      exact hEq i (by simpa [hne] using hi)
theorem uniformLowerBound (h : Legal D (1/4-d)) (hd : 0 ≤ d) (hdmax : d ≤ 1/100) :
    E D F ≥ 691/2000+34/25*d+7/100000 := by
  have hlt : 1/4-d < 1 := by linarith
  obtain ⟨D',h',hF',he⟩ := normalizeList [0,1,2,3,4,5] D h hlt
  have hall : ∀ i : Edge, i ∈ ([0,1,2,3,4,5] : List Edge) := by decide +kernel
  exact (equalMarginalBound h' (fun i => he i (hall i)) hd hdmax).trans hF'
theorem strictInterval (h : Legal D (1/4-d)) (hd : 0 ≤ d) (hdmax : d ≤ 1/100) :
    E D F > 691/2000+34/25*d := by
  linarith [uniformLowerBound h hd hdmax]
theorem strictAtThreeQuarters (h : Legal D (1/4)) : E D F > 691/2000 := by
  have h' : Legal D (1/4-0) := by simpa using h
  simpa using strictInterval h' (by norm_num) (by norm_num)

#print axioms cert1Z
#print axioms cert2Z
#print axioms equalMarginalBound
#print axioms uniformLowerBound
#print axioms strictInterval
#print axioms strictAtThreeQuarters
end
end R079

