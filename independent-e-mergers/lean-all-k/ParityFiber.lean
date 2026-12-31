import Std
namespace P6AllK

/-- The four grid levels are encoded by (sign, near amplitude). -/
abbrev Cell := Bool × Bool

def signParity : List Cell → Bool
  | [] => false
  | x :: xs => xor x.1 (signParity xs)

def ampParity : List Cell → Bool
  | [] => false
  | x :: xs => xor x.2 (ampParity xs)

/-- Parity of every unordered pair of positive signs. -/
def pairParity : List Cell → Bool
  | [] => false
  | x :: xs => xor (x.1 && signParity xs) (pairParity xs)

def inSupport (xs : List Cell) : Bool := ampParity xs == pairParity xs

/-- There is exactly one amplitude for each sign once the other coordinates are fixed. -/
def requiredAmp (s : Bool) (xs : List Cell) : Bool :=
  xor (ampParity xs) (xor (s && signParity xs) (pairParity xs))

theorem fiber_support (xs : List Cell) (s a : Bool) :
    inSupport ((s,a)::xs) = (a == requiredAmp s xs) := by
  unfold inSupport requiredAmp
  simp only [ampParity, pairParity]
  cases s <;> cases a <;> cases signParity xs <;>
    cases ampParity xs <;> cases pairParity xs <;> rfl

/-- The integer-scaled centered grid value is 2(z-1). -/
def centered (x : Cell) : Int :=
  if x.1 then (if x.2 then 1 else 2) else (if x.2 then -1 else -2)

/-- Unnormalised weight factor is 1/|z-1|. -/
def invDist (x : Cell) : Nat := if x.2 then 2 else 1

theorem signed_weight (s a : Bool) :
    (invDist (s,a) : Int) * centered (s,a) = if s then 2 else -2 := by
  cases s <;> cases a <;> decide

theorem fiber_mass_positive (xs : List Cell) :
    0 < invDist (false, requiredAmp false xs) +
        invDist (true, requiredAmp true xs) := by
  unfold invDist
  cases requiredAmp false xs <;> cases requiredAmp true xs <;> decide

/-- The weighted first centered moment cancels on each fiber. -/
theorem fiber_centered_zero (xs : List Cell) :
    (invDist (false, requiredAmp false xs) : Int) *
      centered (false, requiredAmp false xs) +
    (invDist (true, requiredAmp true xs) : Int) *
      centered (true, requiredAmp true xs) = 0 := by
  rw [signed_weight, signed_weight]
  decide

/-- Four-cell obstruction: local amplitudes cannot satisfy all four equations. -/
theorem four_cell (xs : List Cell) (a b : Bool → Bool) :
    ¬ (inSupport ((false,a false)::(false,b false)::xs) = true ∧
       inSupport ((false,a false)::(true,b true)::xs) = true ∧
       inSupport ((true,a true)::(false,b false)::xs) = true ∧
       inSupport ((true,a true)::(true,b true)::xs) = true) := by
  unfold inSupport
  simp only [ampParity,pairParity,signParity]
  cases a false <;> cases a true <;> cases b false <;> cases b true <;>
    cases ampParity xs <;> cases pairParity xs <;> cases signParity xs <;> decide

/-- Adjacent swaps preserve both parities and the support predicate. -/
theorem sign_swap (x y : Cell) (xs : List Cell) :
    signParity (x::y::xs) = signParity (y::x::xs) := by
  simp only [signParity]
  cases x.1 <;> cases y.1 <;> cases signParity xs <;> rfl

theorem amp_swap (x y : Cell) (xs : List Cell) :
    ampParity (x::y::xs) = ampParity (y::x::xs) := by
  simp only [ampParity]
  cases x.2 <;> cases y.2 <;> cases ampParity xs <;> rfl

theorem pair_swap (x y : Cell) (xs : List Cell) :
    pairParity (x::y::xs) = pairParity (y::x::xs) := by
  simp only [pairParity,signParity]
  cases x.1 <;> cases y.1 <;> cases signParity xs <;> cases pairParity xs <;> rfl

theorem sign_perm {xs ys : List Cell} (h : xs.Perm ys) :
    signParity xs = signParity ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [signParity, ih]
  | swap x y xs => exact sign_swap _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem amp_perm {xs ys : List Cell} (h : xs.Perm ys) :
    ampParity xs = ampParity ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [ampParity, ih]
  | swap x y xs => exact amp_swap _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pair_perm {xs ys : List Cell} (h : xs.Perm ys) :
    pairParity xs = pairParity ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [pairParity, ih, sign_perm h]
  | swap x y xs => exact pair_swap _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem support_perm {xs ys : List Cell} (h : xs.Perm ys) :
    inSupport xs = inSupport ys := by
  unfold inSupport
  rw [amp_perm h, pair_perm h]

/-- Moving the distinguished coordinate to any position gives the same fiber. -/
theorem support_at_position (pre post : List Cell) (s a : Bool) :
    inSupport (pre ++ (s,a)::post) = (a == requiredAmp s (pre++post)) := by
  have h : (pre ++ (s,a)::post).Perm ((s,a)::(pre++post)) := by
    induction pre with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
      exact (List.Perm.cons x ih).trans (List.Perm.swap _ _ _)
  rw [support_perm h, fiber_support]


/-- Product of inverse-distance factors, before imposing the parity equation. -/
def weightProd : List Cell → Nat
  | [] => 1
  | x::xs => invDist x * weightProd xs

def rawWeight (xs : List Cell) : Nat :=
  if inSupport xs then weightProd xs else 0

theorem weight_prod_append (xs ys : List Cell) :
    weightProd (xs++ys) = weightProd xs * weightProd ys := by
  induction xs with
  | nil => simp [weightProd]
  | cons x xs ih => simp [weightProd, ih, Nat.mul_assoc]

theorem weight_prod_perm {xs ys : List Cell} (h : xs.Perm ys) :
    weightProd xs = weightProd ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [weightProd, ih]
  | swap x y xs => simp only [weightProd]; rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (invDist x) (invDist y)]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem raw_weight_perm {xs ys : List Cell} (h : xs.Perm ys) :
    rawWeight xs = rawWeight ys := by
  unfold rawWeight
  rw [support_perm h, weight_prod_perm h]

theorem weight_prod_positive (xs : List Cell) : 0 < weightProd xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [weightProd]
    apply Nat.mul_pos _ ih
    unfold invDist
    cases x.2 <;> decide

theorem raw_weight_first (xs : List Cell) (s a : Bool) :
    rawWeight ((s,a)::xs) =
      if a == requiredAmp s xs then invDist (s,a) * weightProd xs else 0 := by
  unfold rawWeight
  rw [fiber_support]
  rfl

/-- Actual weighted conditional centered sum over all four grid coordinates. -/
theorem full_fiber_moment (xs : List Cell) :
    (rawWeight ((false,false)::xs) : Int) * centered (false,false) +
    (rawWeight ((false,true)::xs) : Int) * centered (false,true) +
    (rawWeight ((true,false)::xs) : Int) * centered (true,false) +
    (rawWeight ((true,true)::xs) : Int) * centered (true,true) = 0 := by
  simp only [raw_weight_first, centered, invDist]
  cases requiredAmp false xs <;> cases requiredAmp true xs <;> simp <;> omega

theorem full_fiber_mass (xs : List Cell) :
    0 < rawWeight ((false,false)::xs) +
        rawWeight ((false,true)::xs) +
        rawWeight ((true,false)::xs) +
        rawWeight ((true,true)::xs) := by
  have hp := weight_prod_positive xs
  simp only [raw_weight_first, invDist]
  cases requiredAmp false xs <;> cases requiredAmp true xs <;> simp <;> omega

/-- Positive support exists at every dimension. -/
theorem all_zero_support (n : Nat) :
    signParity (List.replicate n (false,false)) = false ∧
    ampParity (List.replicate n (false,false)) = false ∧
    pairParity (List.replicate n (false,false)) = false ∧
    weightProd (List.replicate n (false,false)) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [List.replicate_succ, signParity, ampParity, pairParity, weightProd, invDist, ih]

theorem raw_weight_all_zero (n : Nat) :
    rawWeight (List.replicate n (false,false)) = 1 := by
  obtain ⟨_,ha,hp,hw⟩ := all_zero_support n
  simp [rawWeight,inSupport,ha,hp,hw]

theorem raw_weight_at_position (pre post : List Cell) (s a : Bool) :
    rawWeight (pre ++ (s,a)::post) = rawWeight ((s,a)::(pre++post)) := by
  apply raw_weight_perm
  induction pre with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (List.Perm.cons x ih).trans (List.Perm.swap _ _ _)

theorem full_fiber_moment_at_position (pre post : List Cell) :
    (rawWeight (pre ++ (false,false)::post) : Int) * centered (false,false) +
    (rawWeight (pre ++ (false,true)::post) : Int) * centered (false,true) +
    (rawWeight (pre ++ (true,false)::post) : Int) * centered (true,false) +
    (rawWeight (pre ++ (true,true)::post) : Int) * centered (true,true) = 0 := by
  simp only [raw_weight_at_position]
  exact full_fiber_moment (pre++post)

#print axioms weight_prod_append
#print axioms weight_prod_perm
#print axioms raw_weight_perm
#print axioms weight_prod_positive
#print axioms raw_weight_first
#print axioms full_fiber_moment
#print axioms full_fiber_mass
#print axioms all_zero_support
#print axioms raw_weight_all_zero
#print axioms raw_weight_at_position
#print axioms full_fiber_moment_at_position
#print axioms fiber_support
#print axioms signed_weight
#print axioms fiber_mass_positive
#print axioms fiber_centered_zero
#print axioms four_cell
#print axioms sign_swap
#print axioms amp_swap
#print axioms pair_swap
#print axioms sign_perm
#print axioms amp_perm
#print axioms pair_perm
#print axioms support_perm
#print axioms support_at_position
end P6AllK
