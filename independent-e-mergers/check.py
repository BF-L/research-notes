"""Exact finite two-input grid checks; not a proof of the continuous theorem."""
from fractions import Fraction as F
Q = ((1,0,0,1),(0,4,4,0),(0,4,0,2),(1,0,2,0))
G = (F(0),F(1,2),F(3,2),F(2))
W = tuple(tuple(int(v>0) for v in row) for row in Q)
assert sum(map(sum,Q)) == 19
for m in (Q,tuple(zip(*Q))):
    assert all(sum(p*(x-1) for p,x in zip(r,G))==0 for r in m)
D = 6+F(8,9)
P = [[(3*(x+y)+W[i][j])/D for j,y in enumerate(G)] for i,x in enumerate(G)]
assert sum(Q[i][j]*P[i][j]/19 for i in range(4) for j in range(4)) == F(63,62)
ext = [(F(1,3),0,F(2,3),0),(F(1,2),0,0,F(1,2)),(0,F(1,2),F(1,2),0),(0,F(2,3),0,F(1,3))]
B = [[sum(p[i]*q[j]*W[i][j] for i in range(4) for j in range(4)) for q in ext] for p in ext]
assert max(map(max,B)) == F(5,6)
assert all(P[i+1][j]>P[i][j] and P[j][i+1]>P[j][i] for i in range(3) for j in range(4))
print('PASS: exact conditional means, 63/62 separating payoff, 5/6 bonus bound, positive grid slopes')
for row in B:
    print(' '.join(map(str,row)))
