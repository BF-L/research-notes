import Matrix43
open scoped BigOperators

namespace Residual43
def Cone (n : ℕ) (x : ℕ → ℝ) := (∀ i<n, 0≤x i) ∧ ∀ i j, i≤j → j<n → x i≤x j
def shift (x : ℕ → ℝ) (k : ℕ) (t : ℝ) (i : ℕ) := x i + if i<k then t else 0
theorem down {n k : ℕ} {x : ℕ → ℝ} (hx : Cone n x) (hp : 0<x 0) :
    ∃ e : ℝ, 0<e ∧ ∀ t, 0<t → t≤e → Cone n (shift x k (-t)) := by
  refine ⟨x 0,hp,?_⟩
  intro t ht he
  constructor
  · intro i hi
    have h := hx.2 0 i (Nat.zero_le _) hi
    have p := hx.1 i hi
    unfold shift
    split <;> linarith
  · intro i j hij hj
    have h := hx.2 i j hij hj
    unfold shift
    split <;> split <;> first | linarith | omega
theorem up {n k : ℕ} {x : ℕ → ℝ} (hx : Cone n x) (gap : k=n ∨ k=0 ∨ x (k-1)<x k) :
    ∃ e : ℝ, 0<e ∧ ∀ t, 0<t → t≤e → Cone n (shift x k t) := by
  have bridge : ∃ e : ℝ, 0<e ∧ ∀ i j, i<k → k≤j → j<n → x i+e≤x j := by
    rcases gap with h|h|h
    · exact ⟨1,by norm_num,by intro i j hi hj hn; omega⟩
    · exact ⟨1,by norm_num,by intro i j hi hj hn; omega⟩
    · refine ⟨x k-x (k-1),sub_pos.mpr h,?_⟩
      intro i j hi hj hn
      have a := hx.2 i (k-1) (by omega) (by omega)
      have b := hx.2 k j hj hn
      linarith
  obtain ⟨e,he,H⟩ := bridge
  refine ⟨e,he,?_⟩
  intro t ht ht'
  constructor
  · intro i hi
    have h := hx.1 i hi
    unfold shift
    split <;> linarith
  · intro i j hij hj
    have h := hx.2 i j hij hj
    by_cases a : i<k <;> by_cases b : j<k <;> simp [shift,a,b]
    all_goals first | exact h | omega | have hh := H i j a (by omega) hj; linarith
end Residual43
#print axioms Residual43.up
#print axioms Residual43.down
namespace Residual43
def lin (n : ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Finset.range n, M i j*x j
def form (n : ℕ) (M : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) := ∑ i ∈ Finset.range n, x i*lin n M y i
theorem plus (n : ℕ) (M : ℕ → ℕ → ℝ) (x v y : ℕ → ℝ) (t : ℝ) :
    form n M (fun i=>x i+t*v i) y = form n M x y+t*form n M v y := by
  simp only [form, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
theorem swap (n : ℕ) (M : ℕ → ℕ → ℝ) (sym : ∀ i j, M i j=M j i) (x y : ℕ → ℝ) :
    form n M x y=form n M y x := by
  unfold form lin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sym j i]
  ring
theorem expand (n : ℕ) (M : ℕ → ℕ → ℝ) (sym : ∀ i j, M i j=M j i) (x v : ℕ → ℝ) (t : ℝ) :
    form n M (fun i=>x i+t*v i) (fun i=>x i+t*v i) =
    form n M x x + t*(2*form n M v x+t*form n M v v) := by
  rw [plus, swap n M sym x (fun i=>x i+t*v i), plus, swap n M sym v (fun i=>x i+t*v i), plus,swap n M sym x v]
  ring
theorem prefixNec (n k : ℕ) (M : ℕ → ℕ → ℝ) (sym : ∀ i j, M i j=M j i)
    (x : ℕ → ℝ) (hx : Cone n x) (hp : 0<x 0) (hz : form n M x x=0)
    (opt : ∀ y, Cone n y → form n M y y ≤ 0) :
    let v : ℕ → ℝ := fun i=> if i<k then 1 else 0
    0≤form n M v x ∧ ((k=n ∨ k=0 ∨ x (k-1)<x k) → form n M v x=0) := by
  dsimp only
  let v : ℕ → ℝ := fun i=> if i<k then 1 else 0
  change 0≤form n M v x ∧ _
  have idn (t : ℝ) : (fun i=>x i+t*v i)=shift x k t := by
    funext i
    by_cases hi : i<k <;> simp [v,shift,hi]
  obtain ⟨e,he,H⟩ := down (k:=k) hx hp
  have neg := Residual42.oneSide (-(form n M v x)) (form n M v v) e he (by
    intro t ht hte
    have h := opt _ (H t ht hte)
    rw [←idn,expand n M sym,hz] at h
    linarith only [h])
  constructor
  · linarith
  · intro g
    obtain ⟨f,hf,J⟩ := up hx g
    have pos := Residual42.oneSide (form n M v x) (form n M v v) f hf (by
      intro t ht htf
      have h := opt _ (J t ht htf)
      rw [←idn,expand n M sym,hz] at h
      linarith)
    linarith
end Residual43
#print axioms Residual43.prefixNec
namespace Residual43
theorem allBlocks (n : ℕ) (r s x y : ℕ → ℝ) (hs : ∀ i,s (i+1)=s i+r i)
    (h0 : s 0=0) (hn : s n=0) (hp : ∀ i<n,0<x i)
    (hy : Cone n y) (hx : Cone n x) (pref : ∀ j≤n,0≤s j)
    (cut : ∀ i,i+1<n → x i<x (i+1) → s (i+1)=0) :
    (∑ i ∈ Finset.range n,r i*(y i^2/x i))≤0 := by
  rw [Residual42.abel r s (fun i=>y i^2/x i) hs n,h0,hn]
  have h : 0≤∑ i ∈ Finset.range n,s (i+1)*(y (i+1)^2/x (i+1)-y i^2/x i) := by
    apply Finset.sum_nonneg
    intro i hi
    have hlt := Finset.mem_range.mp hi
    by_cases j : i+1<n
    · have le := hx.2 i (i+1) (Nat.le_succ i) j
      rcases le.lt_or_eq with h|h
      · rw [cut i j h,zero_mul]
      · rw [←h]
        apply mul_nonneg (pref _ (by omega)) (sub_nonneg.mpr ?_)
        apply div_le_div_of_nonneg_right _ (hp i hlt).le
        have a := hy.1 i hlt
        have b := hy.2 i (i+1) (Nat.le_succ i) j
        nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0≤y (i+1)+y i by linarith)]
    · have eq : i+1=n := by omega
      rw [eq,hn,zero_mul]
  linarith
end Residual43
#print axioms Residual43.allBlocks
namespace Residual43
def shifted (T : ℕ → ℕ → ℝ) (l : ℝ) (i j : ℕ) := T i j - if i=j then l else 0
theorem rowShift (n) (T : ℕ → ℕ → ℝ) (l) (x : ℕ → ℝ) {i} (hi : i<n) :
    lin n (shifted T l) x i = lin n T x i-l*x i := by
  simp [lin,shifted, sub_mul,Finset.sum_sub_distrib,ite_mul,Finset.mem_range.mpr hi]
theorem objShift (n) (T : ℕ → ℕ → ℝ) (l) (y : ℕ → ℝ) :
    form n (shifted T l) y y =
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,T i j*(y i*y j))-l*∑ i ∈ Finset.range n,y i^2 := by
  unfold form
  rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rowShift _ _ _ _ (Finset.mem_range.mp hi),mul_sub]
  simp only [lin,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intros
    ring
  · ring
theorem pre (n k) (hk : k≤n) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    form n M (fun i=> if i<k then 1 else 0) x = ∑ i ∈ Finset.range k,lin n M x i := by
  unfold form
  rw [←Finset.sum_subset (s₁:=Finset.range k) (s₂:=Finset.range n) (Finset.range_mono hk) (f:=fun i=> (if i<k then (1:ℝ) else 0)*lin n M x i) (by intro i hi hn; simp [Finset.mem_range] at hn; simp [hn.not_gt])]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]
end Residual43
namespace Residual43
theorem optimum_iff (n : ℕ) (hn : 0<n) (T : ℕ → ℕ → ℝ) (sym : ∀ i j,T i j=T j i)
    (nn : ∀ i<n,∀ j<n,0≤T i j) (x : ℕ → ℝ) (hx : Cone n x) (hp : ∀ i<n,0<x i)
    (l : ℝ) (value : form n (shifted T l) x x=0) :
    (∀ y, Cone n y → form n (shifted T l) y y≤0) ↔
    ∀ k≤n, let S := ∑ i ∈ Finset.range k, (lin n T x i-l*x i)
           0≤S ∧ ((k=n ∨ k=0 ∨ x (k-1)<x k) → S=0) := by
  constructor
  · intro opt k hk
    have sm : ∀ i j,shifted T l i j=shifted T l j i := by
      intro i j
      by_cases e : i=j
      · subst j; rfl
      · simp [shifted,e,Ne.symm e,sym i j]
    have h := prefixNec n k _ sm x hx (hp 0 hn) value opt
    dsimp only at h ⊢
    rw [pre n k hk] at h
    have eq := Finset.sum_congr (s₁:=Finset.range k) rfl (fun i hi=>rowShift n T l x (i:=i) (lt_of_lt_of_le (Finset.mem_range.mp hi) hk))
    rwa [eq] at h
  · intro H y hy
    let r := fun i=>lin n T x i-l*x i
    let s := fun k=>∑ i ∈ Finset.range k,r i
    have h := allBlocks n r s x y (by intro i; exact Finset.sum_range_succ _ _) (by simp [s])
      ((H n le_rfl).2 (Or.inl rfl)) hp hy hx (fun j hj=>(H j hj).1)
      (fun i hi h=>(H (i+1) hi.le).2 (Or.inr (Or.inr (by simpa using h))))
    rw [objShift]
    exact (Residual42.residualBound _ T x y l (fun i _ j _=>sym i j)
      (fun i hi j hj=>nn i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
      (fun i hi=>hp i (Finset.mem_range.mp hi))).trans h
end Residual43
#print axioms Residual43.optimum_iff
