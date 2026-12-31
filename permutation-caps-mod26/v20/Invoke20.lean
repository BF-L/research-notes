import Final20
#check Cap26.permutation_cap_le20
#print axioms Cap26.permutation_cap_le20
example {l : List Cap26.Pt} (h : Cap26.Cap l) : l.length ≤ 20 :=
  Cap26.permutation_cap_le20 h
example : ([] : List Cap26.Pt).length ≤ 20 := by
  apply Cap26.permutation_cap_le20
  simp [Cap26.Cap]
