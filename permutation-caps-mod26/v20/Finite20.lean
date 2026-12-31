import Final
namespace Cap26Finite22
open Arc13

def coreB (X Y R : List Pt) : Bool :=
  (meet X Y).all (fun p => decide (p ∈ R)) &&
    R.all (fun p => decide ((p ∈ X ∨ p ∈ Y) → (p ∈ X ∧ p ∈ Y)))

def Core (X Y R : List Pt) : Prop :=
  (∀ p, p ∈ X → p ∈ Y → p ∈ R) ∧
  (∀ p, p ∈ R → (p ∈ X ∨ p ∈ Y) → p ∈ X ∧ p ∈ Y)

theorem core_true {X Y R : List Pt} (h : Core X Y R) : coreB X Y R = true := by
  simp only [coreB, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun p hp => h.1 p (List.mem_filter.mp hp).1
    (of_decide_eq_true (List.mem_filter.mp hp).2),fun p hp => h.2 p hp⟩

theorem core_transport {X Y R U V W : List Pt} (h : Core X Y R)
    (ex : ∀ p : Pt, p ∈ U ↔ p ∈ X) (ey : ∀ p : Pt, p ∈ V ↔ p ∈ Y)
    (er : ∀ p : Pt, p ∈ W ↔ p ∈ R) : Core U V W := by
  unfold Core at *
  simpa only [ex,ey,er] using h

def three7 : Bool :=
  let C := candidates 8
  let D := candidates 9
  C.all fun X => C.all fun Y =>
    (meet X Y).length != 7 || D.all fun R => !coreB X Y R

set_option maxRecDepth 8192 in
theorem verifyThree7 : three7 = true := by native_decide

theorem reject_13_12_12 {X Y R : List Pt} (hx : Framed X 8) (hy : Framed Y 8)
    (hr : Framed R 9) (hm : (meet X Y).length = 7) (hc : Core X Y R) : False := by
  obtain ⟨U,hU,ex⟩ := search_complete hx
  obtain ⟨V,hV,ey⟩ := search_complete hy
  obtain ⟨W,hW,er⟩ := search_complete hr
  have hl := (meet_len_congr (nodup_candidates hU) hx.nd ex ey).trans hm
  have hv := List.all_eq_true.mp (List.all_eq_true.mp verifyThree7 U hU) V hV
  rw [hl] at hv
  have h' : (candidates 9).all (fun W => !coreB U V W) = true := by simpa using hv
  have hn := List.all_eq_true.mp h' W hW
  simp [core_true (core_transport hc ex ey er)] at hn

def xorList (X Y : List Pt) : List Pt :=
  X.filter (fun p => decide (p ∉ Y)) ++ Y.filter (fun p => decide (p ∉ X))

def Diff (X Y : List Pt) (p : Pt) : Prop :=
  (p ∈ X ∧ p ∉ Y) ∨ (p ∈ Y ∧ p ∉ X)

def Clean (S : Pt → Prop) : Prop :=
  ∀ a b c, S a → S b → S c → a ≠ b → a ≠ c → b ≠ c → good a b c = true

def gPair (L : List Pt) : Bool :=
  L.all fun a => L.all fun b => L.all fun c =>
    !(a != b && a != c && b != c) || good a b c

theorem gPair_true {L : List Pt} (h : Clean (fun p => p ∈ L)) :
    gPair L = true := by
  unfold gPair
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro c hc
  cases e : (a != b && a != c && b != c)
  · simp [e]
  · simp only [Bool.and_eq_true,bne_iff_ne] at e
    simp [h a b c ha hb hc e.1.1 e.1.2 e.2]

def bcList (X Y : List Pt) (i j : Pt) : List Pt :=
  (xorList X Y).filter fun p => p != i && p != j

def bdList (X R : List Pt) (i j : Pt) : List Pt :=
  j :: (xorList X R).filter (fun p => p != i)

def noMarks (X Y : List Pt) : List (Pt × Pt) :=
  (X.filter (fun p => decide (p ∉ Y))).flatMap fun i =>
    ((Y.filter (fun p => decide (p ∉ X))).filter fun j => gPair (bcList X Y i j)).map
      fun j => (i,j)

def three6 : Bool :=
  let C := candidates 8
  let D := candidates 7
  C.all fun X => C.all fun Y =>
    (meet X Y).length != 6 ||
      let M := noMarks X Y
      M.isEmpty || D.all fun R => !coreB X Y R ||
        M.all fun e => !gPair (bdList X R e.1 e.2)

set_option maxRecDepth 8192 in
theorem verifyThree6 : three6 = true := by native_decide

theorem reject_12_12_11_marked {X Y R : List Pt} (hx : Framed X 8) (hy : Framed Y 8)
    (hr : Framed R 7) (hm : (meet X Y).length = 6) (hc : Core X Y R)
    {i j : Pt} (hi : i ∈ X) (hi' : i ∉ Y) (hj : j ∈ Y) (hj' : j ∉ X)
    (hBC : Clean (fun p => Diff X Y p ∧ p ≠ i ∧ p ≠ j))
    (hBD : Clean (fun p => p = j ∨ (Diff X R p ∧ p ≠ i))) : False := by
  obtain ⟨U,hU,ex⟩ := search_complete hx
  obtain ⟨V,hV,ey⟩ := search_complete hy
  obtain ⟨W,hW,er⟩ := search_complete hr
  have hl := (meet_len_congr (nodup_candidates hU) hx.nd ex ey).trans hm
  have hbc : gPair (bcList U V i j) = true := by
    apply gPair_true
    simpa only [bcList,xorList,List.mem_filter,List.mem_append,decide_eq_true_eq,
      Bool.and_eq_true,bne_iff_ne,ex,ey,Diff] using hBC
  have hbd : gPair (bdList U W i j) = true := by
    apply gPair_true
    simpa only [bdList,xorList,List.mem_cons,List.mem_filter,List.mem_append,decide_eq_true_eq,
      bne_iff_ne,ex,er,Diff] using hBD
  have he : (i,j) ∈ noMarks U V := by
    apply List.mem_flatMap.mpr
    refine ⟨i,?_,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
    · simp [ex,ey,hi,hi']
    · simp [ex,ey,hj,hj',hbc]
  have hne : (noMarks U V).isEmpty = false := by
    cases h : noMarks U V with
    | nil => simp [h] at he
    | cons x xs => rfl
  have hv := List.all_eq_true.mp (List.all_eq_true.mp verifyThree6 U hU) V hV
  rw [hl] at hv
  have h' : (candidates 7).all (fun W => !coreB U V W ||
        (noMarks U V).all (fun e => !gPair (bdList U W e.1 e.2))) = true := by
    simpa [hne] using hv
  have hW' := List.all_eq_true.mp h' W hW
  simp only [core_true (core_transport hc ex ey er), Bool.not_true, Bool.false_or] at hW'
  have hn := List.all_eq_true.mp hW' (i,j) he
  simp [hbd] at hn

#print axioms reject_13_12_12
#print axioms reject_12_12_11_marked
end Cap26Finite22
