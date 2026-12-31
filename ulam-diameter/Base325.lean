import Input
namespace R059

def total {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + total w xs

def frontierMass {α : Type} (children : α → List α) (w : α → Nat) :
    Nat → α → Nat
  | 0, x => w x
  | k+1, x => total (frontierMass children w k) (children x)

theorem total_bound {α : Type} {f g : α → Nat} (c : Nat)
    (h : ∀ x, f x ≤ c * g x) (xs : List α) :
    total f xs ≤ c * total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simpa [total, Nat.mul_add] using Nat.add_le_add (h x) ih

theorem frontier_bound {α : Type} (children : α → List α) (w : α → Nat)
    (B : Nat) (h : ∀ x, total w (children x) ≤ B * w x) (k : Nat) :
    ∀ x, frontierMass children w k x ≤ B^k * w x := by
  induction k with
  | zero => intro x; simp [frontierMass]
  | succ k ih =>
    intro x
    calc
      frontierMass children w (k+1) x ≤ B^k * total w (children x) :=
        total_bound (B^k) ih (children x)
      _ ≤ B^k * (B * w x) := Nat.mul_le_mul_left _ (h x)
      _ = B^(k+1) * w x := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem cover_mass {α : Type} (children : α → List α) (height : α → Nat)
    (d s : Nat) (root : α) (hroot : height root = 0)
    (hstep : ∀ x, total (fun y => (17*d)^height y) (children x)
        ≤ (500*d^2) * (17*d)^height x) :
    frontierMass children (fun y => (17*d)^height y) (2*s) root
      ≤ (500*d^2)^(2*s) := by
  simpa [hroot] using
    frontier_bound children (fun y => (17*d)^height y) (500*d^2) hstep (2*s) root

#print axioms cover_mass
end R059
namespace R059
structure ANode (α : Type) where
  free : List α
  center : List α
  extra : Nat
  height : Nat
  allowance : Nat

def eraseSet [DecidableEq α] (xs ds : List α) := xs.filter (fun x => !ds.contains x)

def fits [DecidableEq α] (v : ANode α) (γ E H : List α) : Prop :=
  E.Nodup ∧ E.length = v.extra ∧ (∀ x ∈ E, x ∉ v.free ∧ x ∈ v.center) ∧
  H.Nodup ∧ H.length ≤ v.height ∧
  (let residual := eraseSet γ (v.free ++ E)
   let κ := eraseSet v.center E
   (∀ x ∈ H, x ∈ κ) ∧ eraseSet residual H = eraseSet κ H ∧
   ∀ x ∈ κ, residual.idxOf x ≤ κ.idxOf x + v.allowance ∧
            κ.idxOf x ≤ residual.idxOf x + v.allowance)

def aChild (v : ANode α) := { v with height := v.height - 1, allowance := v.allowance + 1 }

def aList (v : ANode α) := if 0 < v.height then [aChild v] else []

theorem a_covers [DecidableEq α] {v : ANode α} {γ E H : List α}
    (hw : fits v γ E H) (hlt : H.length < v.height) :
    aChild v ∈ aList v ∧ fits (aChild v) γ E H := by
  have hp : 0 < v.height := by omega
  refine ⟨by simp [aList, hp], ?_⟩
  rcases hw with ⟨h1,h2,h3,h4,_,h5,h6,h7⟩
  refine ⟨h1,h2,h3,h4,by change H.length ≤ v.height - 1; omega,h5,h6,?_⟩
  intro x hx
  obtain ⟨u,w⟩ := h7 x hx
  exact ⟨Nat.le_trans u (Nat.le_succ _), Nat.le_trans w (Nat.le_succ _)⟩

theorem a_budget (d : Nat) (v : ANode α) :
    total (fun y : ANode α => (17*d)^y.height) (aList v) * (17*d)
      ≤ (17*d)^v.height := by
  cases hh : v.height with
  | zero => simp [aList, hh, total]
  | succ k => simp [aList, hh, total, aChild, Nat.pow_succ]
#print axioms a_covers
#print axioms a_budget
end R059
namespace R059
variable {α : Type} [DecidableEq α]

def bChild (v : ANode α) (x : α) : ANode α :=
  { v with free := x :: v.free, center := eraseSet v.center [x],
           extra := v.extra - 1, allowance := v.allowance + 1 }

def bList (v : ANode α) (K : List α) :=
  if 0 < v.extra then
    (K.filter (fun x => v.center.contains x && !v.free.contains x)).map (bChild v)
  else []

theorem b_orders (γ C π E : List α) {x : α} (hx : x ∈ E) :
    eraseSet γ ((x :: C) ++ E.erase x) = eraseSet γ (C ++ E) ∧
    eraseSet (eraseSet π [x]) (E.erase x) = eraseSet π E := by
  constructor
  · unfold eraseSet
    apply List.filter_congr
    intro y _
    apply Bool.eq_iff_iff.mpr
    by_cases e : y = x
    · subst y; simp [hx]
    · simp [List.mem_erase_of_ne e,e]
  · unfold eraseSet
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    apply Bool.eq_iff_iff.mpr
    by_cases e : y = x
    · subst y; simp [hx]
    · simp [List.mem_erase_of_ne e,e]

theorem b_covers {v : ANode α} {γ E H K : List α} {x : α}
    (hw : fits v γ E H) (hx : x ∈ E) (hk : x ∈ K) :
    bChild v x ∈ bList v K ∧ fits (bChild v x) γ (E.erase x) H := by
  rcases hw with ⟨nd,len,sub,nh,lh,hκ,eq,disp⟩
  have hp : 0 < v.extra := len ▸ List.length_pos_of_mem hx
  obtain ⟨nf,mc⟩ := sub x hx
  constructor
  · rw [bList,if_pos hp]
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hk,by simp [nf,mc]⟩,rfl⟩
  refine ⟨nd.erase x,by simp [bChild,List.length_erase_of_mem hx,len],?_,nh,lh,?_⟩
  · intro y hy
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hy
    obtain ⟨a,b⟩ := sub y mem
    simp [bChild,eraseSet,ne,a,b]
  · obtain ⟨u,w⟩ := b_orders γ v.free v.center E hx
    dsimp only [bChild]
    rw [u,w]
    refine ⟨hκ,eq,?_⟩
    intro y hy
    obtain ⟨l,r⟩ := disp y hy
    exact ⟨Nat.le_trans l (Nat.le_succ _),Nat.le_trans r (Nat.le_succ _)⟩

theorem b_budget (d : Nat) (v : ANode α) (K : List α) (hk : K.length ≤ 9*d) :
    total (fun y : ANode α => (17*d)^y.height) (bList v K)
      ≤ 9*d * (17*d)^v.height := by
  have eq (l : List α) : total (fun y : ANode α => (17*d)^y.height)
      (l.map (bChild v)) = l.length * (17*d)^v.height := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      rw [List.map_cons,total,ih,List.length_cons,Nat.succ_mul l.length,Nat.add_comm]
      rfl
  unfold bList
  split
  · rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (List.length_filter_le _ _) hk)
  · exact Nat.zero_le _

def meets (family : List α → Prop) (v : ANode α) :=
  ∃ γ E H, family γ ∧ fits v γ E H

noncomputable def retainedB (family : List α → Prop) (v : ANode α) (K : List α) :=
  (bList v K).filter (fun w => @decide (meets family w) (Classical.propDecidable _))

theorem retained_cover {v : ANode α} {γ E H K : List α} {x : α}
    {family : List α → Prop} (hf : family γ)
    (hw : fits v γ E H) (hx : x ∈ E) (hk : x ∈ K) :
    bChild v x ∈ retainedB family v K ∧ fits (bChild v x) γ (E.erase x) H := by
  classical
  obtain ⟨mem,fit⟩ := b_covers hw hx hk
  exact ⟨List.mem_filter.mpr ⟨mem,decide_eq_true ⟨γ,E.erase x,H,hf,fit⟩⟩,fit⟩

theorem retained_budget (family : List α → Prop) (d : Nat) (v : ANode α)
    (K : List α) (hk : K.length ≤ 9*d) :
    total (fun y : ANode α => (17*d)^y.height) (retainedB family v K)
      ≤ 9*d * (17*d)^v.height := by
  have aux (f : ANode α → Nat) (p : ANode α → Bool) (l : List (ANode α)) :
      total f (l.filter p) ≤ total f l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      rw [List.filter_cons,total]
      split
      · exact Nat.add_le_add_left ih _
      · exact Nat.le_trans ih (Nat.le_add_left _ _)
  exact Nat.le_trans (aux _ _ _) (b_budget d v K hk)

#print axioms retained_cover
#print axioms retained_budget
#print axioms b_orders
#print axioms b_covers
#print axioms b_budget
end R059
