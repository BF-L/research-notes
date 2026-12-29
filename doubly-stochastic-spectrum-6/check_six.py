"""AI-assisted certificate. Run python3 check_six.py. No dependencies."""
from itertools import permutations, combinations
from math import prod

A = ((0,106,0,0,172,0),
     (131,0,11,0,0,136),
     (0,0,0,278,0,0),
     (11,0,177,0,90,0),
     (136,0,0,0,0,142),
     (0,172,90,0,16,0))
I = range(6)
def check(ok):
    if not ok:
        raise ArithmeticError("certificate mismatch")

check(all(min(r)>=0 and sum(r)==278 for r in (*A,*zip(*A))))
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
check(c==[1,0,-112148,0,2770846696,-21379089600,37550749920])
check(traces[1]==traces[3]==0 and det(A)==c[-1]>0)
check(char(278)==0)
for i,x in enumerate((-278,-222,-195,4,28,195,279)):
    y=char(x)
    check(y==sum(a*x**(6-k) for k,a in enumerate(c)))
    check((-1)**i*y>0)
    print(x,y)
print("PASS: margins, polynomial, six intervals, root 278, traces and determinant")
