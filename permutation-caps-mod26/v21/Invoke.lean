import Final
#print Cap26.Cap
#check Cap26.permutation_cap_le21
#print axioms Cap26.permutation_cap_le21
example {l : List Cap26.Pt} (h : Cap26.Cap l) : l.length ≤ 21 :=
  Cap26.permutation_cap_le21 h
example : ([] : List Cap26.Pt).length ≤ 21 := by
  apply Cap26.permutation_cap_le21
  simp [Cap26.Cap]
