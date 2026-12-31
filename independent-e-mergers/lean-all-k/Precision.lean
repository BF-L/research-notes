import StrongResult
open scoped BigOperators
namespace P6AllK.Precision
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def mass (p : A→ℝ) : ℝ := ∑ a,p a
def balance (c p : A→ℝ) : ℝ := ∑ a,c a*p a
def ProbLaw (c p : A→ℝ) : Prop := (∀ a,0≤p a) ∧ mass p=1 ∧ balance c p=0
def StrictLaw (c p : A→ℝ) : Prop := (∀ a,0<p a) ∧ mass p=1 ∧ balance c p=0

theorem positive_extend (c p b f : A→ℝ) (hp : StrictLaw c p)
    (hb : balance c b=0) (hf : ∀ p',ProbLaw c p'→∑ a,p' a*f a=0) :
    ∑ a,b a*f a=0 := by
  let s := mass b
  let w : A→ℝ := fun a=>b a-s*p a
  let t : ℝ := 1+∑ a, |w a|/p a
  have hs : mass w=0 := by
    unfold mass w
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    change s-s*mass p=0
    rw [hp.2.1]; ring
  have hw : balance c w=0 := by
    calc
      _ = balance c b-s*balance c p := by
        unfold balance w
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _; ring
      _ = 0 := by rw [hb,hp.2.2]; ring
  have ht : 0<t := by
    have H : 0≤∑ a, |w a|/p a := Finset.sum_nonneg (fun a _=>div_nonneg (abs_nonneg _) (hp.1 a).le)
    dsimp [t]; linarith
  let p' : A→ℝ := fun a=>p a+w a/t
  have hpos (a : A) : 0≤p' a := by
    have H : |w a|/p a≤∑ a, |w a|/p a := Finset.single_le_sum
      (f:=fun a=>|w a|/p a) (fun a _=>div_nonneg (abs_nonneg _) (hp.1 a).le) (Finset.mem_univ a)
    have H' : |w a|/p a≤t := by dsimp [t]; linarith
    have H'' := (div_le_iff₀ (hp.1 a)).mp H'
    have H3 : -t*p a≤w a := by
      have HA := neg_abs_le (w a)
      nlinarith
    have H4 : -p a≤w a/t := by
      apply (le_div_iff₀ ht).mpr
      nlinarith
    unfold p'
    linarith
  have hm : mass p'=1 := by
    calc
      _ = mass p+mass w/t := by unfold mass p'; rw [Finset.sum_add_distrib,← Finset.sum_div]
      _ = 1 := by rw [hp.2.1,hs]; ring
  have hbal : balance c p'=0 := by
    calc
      _ = balance c p+balance c w/t := by
        unfold balance p'
        rw [Finset.sum_div,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _; ring
      _ = 0 := by rw [hp.2.2,hw]; ring
  have hP := hf p' ⟨hpos,hm,hbal⟩
  have hP0 := hf p ⟨fun a=>(hp.1 a).le,hp.2⟩
  have he (a : A) : b a=t*p' a+(s-t)*p a := by
    unfold p' w
    field_simp [ne_of_gt ht]
    ring
  calc
    _ = ∑ a,(t*(p' a*f a)+(s-t)*(p a*f a)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [he a]
      ring
    _ = 0 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hP,hP0]; ring

/-- If the balance functional is nonzero, choose a vector of balance one.
The zero functional needs no correction. -/
theorem correction_exists (c : A→ℝ) :
    ∃ v : A→ℝ, ∀ a,c a*balance c v=c a := by
  by_cases h : ∃ a,c a≠0
  · obtain ⟨a,ha⟩ := h
    let v : A→ℝ := fun z=>if z=a then (c a)⁻¹ else 0
    have hv : balance c v=1 := by
      unfold balance v
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      field_simp [ha]
    exact ⟨v,fun z => by rw [hv,mul_one]⟩
  · refine ⟨fun _=>0,?_⟩
    intro a
    have ha : c a=0 := by by_contra H; exact h ⟨a,H⟩
    rw [ha,zero_mul]

def proj (c v : A→ℝ) (a : A) : A→ℝ := fun z=>(if z=a then 1 else 0)-c a*v z

theorem proj_balanced (c v : A→ℝ) (h : ∀ a,c a*balance c v=c a) (a : A) :
    balance c (proj c v a)=0 := by
  unfold balance proj
  simp_rw [mul_sub,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ a)]
  have H : (∑ z,c z*(c a*v z))=c a*balance c v := by
    unfold balance
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; ring
  rw [H,h,sub_self]

def prodExpect : List (A→ℝ) → (List A→ℝ) → ℝ
  | [],f => f []
  | p::ps,f => ∑ z,p z*prodExpect ps (fun xs=>f (z::xs))

theorem ex_add (ps : List (A→ℝ)) (f g : List A→ℝ) :
    prodExpect ps (fun xs=>f xs+g xs)=prodExpect ps f+prodExpect ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [prodExpect,ih,mul_add,Finset.sum_add_distrib]

theorem ex_mul (ps : List (A→ℝ)) (c : ℝ) (f : List A→ℝ) :
    prodExpect ps (fun xs=>c*f xs)=c*prodExpect ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [prodExpect,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _; ring

theorem ex_sub (ps : List (A→ℝ)) (f g : List A→ℝ) :
    prodExpect ps (fun xs=>f xs-g xs)=prodExpect ps f-prodExpect ps g := by
  have e : (fun xs=>f xs-g xs)=(fun xs=>f xs+(-1)*g xs) := by funext; ring
  rw [e,ex_add,ex_mul]; ring

theorem ex_sum (ps : List (A→ℝ)) (s : Finset A) (f : A→List A→ℝ) :
    prodExpect ps (fun xs=>∑ a∈s,f a xs)=∑ a∈s,prodExpect ps (f a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e := ex_mul ps 0 (fun _ : List A=>0)
    simpa using e
  | insert a s ha ih => simp only [Finset.sum_insert ha,ex_add,ih]

def vecSum : Nat→(List A→ℝ)→ℝ
  | 0,f => f []
  | n+1,f => ∑ a,vecSum n (fun xs=>f (a::xs))

theorem vec_add (n : Nat) (f g : List A→ℝ) :
    vecSum n (fun xs=>f xs+g xs)=vecSum n f+vecSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [vecSum,ih,Finset.sum_add_distrib]

theorem vec_mul (n : Nat) (c : ℝ) (f : List A→ℝ) :
    vecSum n (fun xs=>c*f xs)=c*vecSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [vecSum,ih,Finset.mul_sum]

theorem vec_sub (n : Nat) (f g : List A→ℝ) :
    vecSum n (fun xs=>f xs-g xs)=vecSum n f-vecSum n g := by
  have e : (fun xs=>f xs-g xs)=(fun xs=>f xs+(-1)*g xs) := by funext; ring
  rw [e,vec_add,vec_mul]; ring

theorem vec_zero (n : Nat) : vecSum n (fun _ : List A=>0)=0 := by
  have e := vec_mul n 0 (fun _ : List A=>0)
  simpa using e

theorem vec_sum (n : Nat) (s : Finset A) (f : A→List A→ℝ) :
    vecSum n (fun xs=>∑ a∈s,f a xs)=∑ a∈s,vecSum n (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [vec_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha,vec_add,ih]

theorem vec_congr (n : Nat) (f g : List A→ℝ)
    (h : ∀ xs,xs.length=n→f xs=g xs) : vecSum n f=vecSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [vecSum]
    apply Finset.sum_congr rfl
    intro a _
    exact ih _ _ (fun xs hx=>h _ (by simp [hx]))

def Conditional (cs : List (A→ℝ)) (Q : List A→ℝ) : Prop :=
  match cs with
  | [] => True
  | c::cs =>
    (∀ xs, xs.length=cs.length→∑ a,Q (a::xs)*c a=0) ∧
    (∀ a,Conditional cs (fun xs=>Q (a::xs)))

def PreciseZero (cs : List (A→ℝ)) (B : List A→ℝ) : Prop :=
  ∀ ps,List.Forall₂ ProbLaw cs ps→prodExpect ps B=0

/-- Any finite array with the full conditional centered-mean identities
annihilates every multilinear payoff of zero independent mean-one expectation.
Positive references need not be identical by coordinate. -/
theorem conditional_annihilation (cs refs : List (A→ℝ)) (Q B : List A→ℝ)
    (hP : List.Forall₂ StrictLaw cs refs) (hQ : Conditional cs Q) (hB : PreciseZero cs B) :
    vecSum cs.length (fun xs=>Q xs*B xs)=0 := by
  induction cs generalizing refs Q B with
  | nil =>
    have H := hB [] List.Forall₂.nil
    change Q [] * B []=0
    change B []=0 at H
    rw [H,mul_zero]
  | cons c cs ih =>
    cases hP with
    | cons hp hps =>
      obtain ⟨v,hv⟩ := correction_exists c
      obtain ⟨hq0,hqt⟩ := hQ
      let D : List A→ℝ := fun xs=>∑ y,v y*B (y::xs)
      let B' : A→List A→ℝ := fun a xs=>B (a::xs)-c a*D xs
      have hB' (a : A) : PreciseZero cs (B' a) := by
        intro ps hps'
        let f : A→ℝ := fun z=>prodExpect ps (fun xs=>B (z::xs))
        have hf : ∀ p',ProbLaw c p'→∑ z,p' z*f z=0 := by
          intro p' hp'
          exact hB (p'::ps) (List.Forall₂.cons hp' hps')
        have H := positive_extend c _ (proj c v a) f hp (proj_balanced c v hv a) hf
        unfold proj at H
        simp_rw [sub_mul,ite_mul,one_mul,zero_mul] at H
        rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ a)] at H
        have he : (∑ z,c a*v z*f z)=c a*(∑ z,v z*f z) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _; ring
        rw [he] at H
        unfold B' D
        rw [ex_sub,ex_mul,ex_sum]
        simp only [ex_mul]
        exact H
      have Hzero (a : A) := ih _ _ _ hps (hqt a) (hB' a)
      change (∑ a,vecSum cs.length (fun xs=>Q (a::xs)*B (a::xs)))=0
      have Hdecomp (a : A) :
          vecSum cs.length (fun xs=>Q (a::xs)*B (a::xs)) =
          vecSum cs.length (fun xs=>Q (a::xs)*B' a xs) +
          vecSum cs.length (fun xs=>Q (a::xs)*c a*D xs) := by
        rw [← vec_add]
        apply vec_congr
        intro xs _
        unfold B'
        ring
      simp_rw [Hdecomp,Hzero,zero_add]
      rw [← vec_sum]
      calc
        _ = vecSum cs.length (fun _=>0) := by
          apply vec_congr
          intro xs hx
          have e : (∑ a,Q (a::xs)*c a*D xs)=(∑ a,Q (a::xs)*c a)*D xs := by
            rw [Finset.sum_mul]
          rw [e,hq0 xs hx,zero_mul]
        _ = 0 := vec_zero _


theorem prodExpect_one (cs ps : List (A→ℝ)) (h : List.Forall₂ ProbLaw cs ps) :
    prodExpect ps (fun _=>1)=1 := by
  induction h with
  | nil => rfl
  | cons h hp ih =>
    simp only [prodExpect,ih,mul_one]
    exact h.2.1

/-- Section 5: normalized conditional-mean arrays have expectation one
against every precise function. The alphabet is any finite type; the
centered value function is independently specified for every coordinate
and may repeat values, so padding labels is allowed. -/
theorem precise_mixture_expectation_one (cs refs : List (A→ℝ)) (Q B : List A→ℝ)
    (hp : List.Forall₂ StrictLaw cs refs) (hq : Conditional cs Q)
    (hmass : vecSum cs.length Q=1)
    (hB : ∀ ps,List.Forall₂ ProbLaw cs ps→prodExpect ps B=1) :
    vecSum cs.length (fun xs=>Q xs*B xs)=1 := by
  have hprec : PreciseZero cs (fun xs=>B xs-1) := by
    intro ps h
    rw [ex_sub,hB ps h,prodExpect_one cs ps h,sub_self]
  have h := conditional_annihilation cs refs Q (fun xs=>B xs-1) hp hq hprec
  have he : (fun xs=>Q xs*(B xs-1))=(fun xs=>Q xs*B xs-Q xs) := by funext; ring
  rw [he,vec_sub,hmass] at h
  linarith

#print axioms prodExpect_one
#print axioms precise_mixture_expectation_one
#print axioms positive_extend
#print axioms correction_exists
#print axioms proj_balanced
#print axioms conditional_annihilation

end
end P6AllK.Precision
