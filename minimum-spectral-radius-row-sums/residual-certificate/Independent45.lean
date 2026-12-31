import Residual43
open Residual43
theorem invoke45 (n : ℕ) (hn : 0<n) (T : ℕ → ℕ → ℝ) (sym : ∀ i j,T i j=T j i)
    (nn : ∀ i<n,∀ j<n,0≤T i j) (x : ℕ → ℝ) (hx : Cone n x) (hp : ∀ i<n,0<x i)
    (l : ℝ) (value : form n (shifted T l) x x=0) :
    (∀ y, Cone n y → form n (shifted T l) y y≤0) ↔
    ∀ k≤n, let S := ∑ i ∈ Finset.range k, (lin n T x i-l*x i)
           0≤S ∧ ((k=n ∨ k=0 ∨ x (k-1)<x k) → S=0) :=
  Residual43.optimum_iff n hn T sym nn x hx hp l value
#print axioms Residual43.optimum_iff
#print axioms invoke45
