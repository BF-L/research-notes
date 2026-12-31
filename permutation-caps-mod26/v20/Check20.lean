import Final20

#print Cap26.Cap
#print Cap26.aligned
#check Cap26.permutation_cap_le20
example {l : List Cap26.Pt} (h : Cap26.Cap l) : l.length ≤ 20 :=
  Cap26.permutation_cap_le20 h
#print axioms Cap26.permutation_cap_le20
