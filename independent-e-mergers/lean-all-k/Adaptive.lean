import Separation

namespace P6AllK
noncomputable section

def DependsOn (seen : Finset Nat) (w : List Cell → ℝ) : Prop :=
  ∀ xs ys, (∀ i ∈ seen, coord xs i = coord ys i) → w xs = w ys

theorem weight_unread_centered (n i : Nat) (seen : Finset Nat) (w : List Cell → ℝ)
    (hi : i<n) (hfresh : i∉seen) (hw : DependsOn seen w) :
    qExpect n (fun xs => w xs*(centered (coord xs i) : ℝ)) = 0 := by
  let j := n-i-1
  have hn : i+1+j=n := by dsimp [j]; omega
  have H := qExpect_increment_fair i j (fun pre post => w (pre++(false,false)::post))
  rw [hn] at H
  rw [← H]
  apply qExpect_congr
  intro xs hx
  have he : xs.set i (false,false) = xs.take i ++ (false,false)::xs.drop (i+1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos (by omega : i<xs.length)]
  rw [← he]
  have hdep : w xs = w (xs.set i (false,false)) := by
    apply hw
    intro k hk
    have hne : i≠k := by intro h; apply hfresh; simpa [h] using hk
    unfold coord
    rw [List.getElem?_set_ne hne]
  rw [hdep]

def factor (s : ℝ) (x : Cell) : ℝ := 1+s*(value x-1)

theorem unread_factor_fair (n i : Nat) (seen : Finset Nat) (w : List Cell → ℝ)
    (s : ℝ) (hi : i<n) (hfresh : i∉seen) (hw : DependsOn seen w) :
    qExpect n (fun xs => w xs*factor s (coord xs i))=qExpect n w := by
  have H := weight_unread_centered n i seen w hi hfresh hw
  have eq : (fun xs => w xs*factor s (coord xs i)) =
      (fun xs => w xs+(s/2)*(w xs*(centered (coord xs i) : ℝ))) := by
    funext xs
    rw [centered_value]
    unfold factor
    ring
  rw [eq,qExpect_add,qExpect_mul,H]
  ring

inductive Tree where
  | stop
  | bet (i : Nat) (s : ℝ) (next : Cell → Tree)

def Tree.legal (n : Nat) (seen : Finset Nat) : Tree → Prop
  | .stop => True
  | .bet i s next => i<n ∧ i∉seen ∧ 0≤s ∧ s≤1 ∧ ∀ z, (next z).legal n (insert i seen)

def Tree.eval : Tree → List Cell → ℝ
  | .stop,_ => 1
  | .bet i s next,xs => factor s (coord xs i)*(next (coord xs i)).eval xs

def branchWeight (w : List Cell → ℝ) (i : Nat) (s : ℝ) (z : Cell) (xs : List Cell) : ℝ :=
  if coord xs i=z then w xs*factor s z else 0

theorem branch_depends (seen : Finset Nat) (w : List Cell → ℝ) (i : Nat) (s : ℝ) (z : Cell)
    (hw : DependsOn seen w) : DependsOn (insert i seen) (branchWeight w i s z) := by
  intro xs ys ha
  unfold branchWeight
  have h0 := ha i (Finset.mem_insert_self _ _)
  have hw' := hw xs ys (fun k hk => ha k (Finset.mem_insert_of_mem hk))
  rw [h0,hw']

theorem branch_split (w : List Cell → ℝ) (i : Nat) (s : ℝ) (next : Cell → Tree) :
    (fun xs => w xs*(Tree.bet i s next).eval xs) = (fun xs =>
      fourSum (fun z => branchWeight w i s z xs*(next z).eval xs)) := by
  funext xs
  change w xs*(factor s (coord xs i)*(next (coord xs i)).eval xs) = _
  unfold fourSum branchWeight
  rcases h : coord xs i with ⟨u,v⟩
  cases u <;> cases v <;> simp [h] <;> ring

theorem weights_recombine (w : List Cell → ℝ) (i : Nat) (s : ℝ) :
    (fun xs => fourSum (fun z => branchWeight w i s z xs)) =
    (fun xs => w xs*factor s (coord xs i)) := by
  funext xs
  unfold fourSum branchWeight
  rcases h : coord xs i with ⟨u,v⟩
  cases u <;> cases v <;> simp [h]

/-- Any finite adaptive tree, never reading a coordinate twice, is exactly
fair under the dependent law. Auxiliary weights may depend only on the
already-read coordinates. This proves the finite deterministic strategy claim. -/
theorem tree_weighted_fair (n : Nat) (t : Tree) (seen : Finset Nat)
    (w : List Cell → ℝ) (hl : t.legal n seen) (hw : DependsOn seen w) :
    qExpect n (fun xs => w xs*t.eval xs)=qExpect n w := by
  induction t generalizing seen w with
  | stop => simp [Tree.eval]
  | bet i s next ih =>
    obtain ⟨hi,hfresh,hs0,hs1,hn⟩ := hl
    rw [branch_split]
    have H (z : Cell) := ih z (insert i seen) (branchWeight w i s z) (hn z) (branch_depends seen w i s z hw)
    calc
      _ = qExpect n (fun xs => branchWeight w i s (false,false) xs*(next (false,false)).eval xs) +
          qExpect n (fun xs => branchWeight w i s (false,true) xs*(next (false,true)).eval xs) +
          qExpect n (fun xs => branchWeight w i s (true,true) xs*(next (true,true)).eval xs) +
          qExpect n (fun xs => branchWeight w i s (true,false) xs*(next (true,false)).eval xs) := by
            simp only [fourSum,qExpect_add]
      _ = qExpect n (fun xs => fourSum (fun z => branchWeight w i s z xs)) := by
            simp only [H,fourSum,qExpect_add]
      _ = qExpect n w := by
            rw [weights_recombine,unread_factor_fair n i seen w s hi hfresh hw]

theorem tree_fair (n : Nat) (t : Tree) (hl : t.legal n ∅) :
    qExpect n t.eval = 1 := by
  have h := tree_weighted_fair n t ∅ (fun _ => 1) hl (by intro _ _ _; rfl)
  simpa [qExpect_const] using h

theorem tree_initial_fair (n : Nat) (t : Tree) (C : ℝ) (hl : t.legal n ∅) :
    qExpect n (fun xs => C*t.eval xs) = C := by
  rw [qExpect_mul,tree_fair n t hl,mul_one]

/-- The all-K grid counterexample against every legal finite adaptive tree
with initial capital at most one. -/
theorem grid_no_tree_domination (n : Nat) (t : Tree) (C : ℝ)
    (hC : C≤1) (hl : t.legal n ∅) :
    ¬ ∀ xs, xs.length=n → gridF0 n xs≤C*t.eval xs := by
  apply grid_no_domination
  rw [tree_initial_fair n t C hl]
  exact hC

#print axioms weight_unread_centered
#print axioms unread_factor_fair
#print axioms branch_depends
#print axioms branch_split
#print axioms weights_recombine
#print axioms tree_weighted_fair
#print axioms tree_fair
#print axioms tree_initial_fair
#print axioms grid_no_tree_domination
end
end P6AllK
