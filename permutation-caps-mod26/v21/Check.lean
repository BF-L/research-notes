import Final

example {l : List Cap26.Pt} (h : Cap26.Cap l) : l.length ≤ 21 :=
  Cap26.permutation_cap_le21 h

#print Cap26.Pt
#print Cap26.aligned
#print Cap26.Cap
#check Cap26.permutation_cap_le21
#print axioms Cap26.permutation_cap_le21
