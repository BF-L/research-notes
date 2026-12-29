"""AI-assisted certificate. Run python3 check_six.py. No dependencies."""
from itertools import permutations, combinations
from math import prod

A = ((0,5,0,0,17,0),
     (9,0,3,0,0,10),
     (0,0,0,22,0,0),
     (3,0,14,0,5,0),
     (10,0,0,0,0,12),
     (0,17,5,0,0,0))
I = range(6)
def check(ok):
    if not ok:
        raise ArithmeticError("certificate mismatch")

check(all(min(r)>=0 and sum(r)==22 for r in (*A,*zip(*A))))
# Compact permutation-matrix decomposition, in one-based column notation.
perms = ('214563', '514362', '534162', '564312')
weights = (5, 4, 3, 10)
check(all(sorted(p)==list('123456') for p in perms))
check(sum(weights)==22 and all(
    A[i][j]==sum(w for p,w in zip(perms,weights) if int(p[i])==j+1)
    for i in I for j in I))
# Direct determinant by the permutation formula.
def det(M):
    total=0
    for p in permutations(I):
        inv=sum(p[i]>p[j] for i,j in combinations(I,2))
        total+=(-1)**inv*prod(M[i][p[i]] for i in I)
    return total

def char(x):
    return det([[x*(i==j)-A[i][j] for j in I] for i in I])

# Independent Newton recurrence for det(xI - A), descending powers.
power=[[int(i==j) for j in I] for i in I]
traces=[0]
c=[1]
for k in range(1,7):
    power=[[sum(power[i][l]*A[l][j] for l in I) for j in I] for i in I]
    traces.append(sum(power[i][i] for i in I))
    ck,rem=divmod(-sum(c[k-i]*traces[i] for i in range(1,k+1)),k)
    check(rem==0)
    c.append(ck)
check(c==[1,0,-693,0,108678,-167640,47432])
check(traces[1]==traces[3]==0 and det(A)==c[-1]>0)
check(char(22)==0)
expected = (7376160,-801222,47432,-12222,467210,-6494560,7788450)
for i,x in enumerate((-22,-19,0,1,3,18,23)):
    y=char(x)
    check(y==sum(a*x**(6-k) for k,a in enumerate(c)))
    check(y==expected[i] and (-1)**i*y>0)
    print(x,y)
print("PASS: margins, polynomial, six intervals, root 22, traces and determinant")
