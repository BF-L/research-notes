from math import comb,factorial
from functools import cache
from fractions import Fraction
def add(a,b,m=1):
    a=list(a)+[0]*max(0,len(b)-len(a))
    for i,x in enumerate(b): a[i]+=m*x
    while len(a)>1 and not a[-1]: a.pop()
    return tuple(a)
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return tuple(c)
# flat types: zero-block size a and ordinary block sizes l
def parts(n,m=1):
    if n==0:yield ()
    for i in range(m,n+1):
        for p in parts(n-i,i):yield (i,)+p
@cache
def flats(n,q):
    out=[]
    for a in range(n+1):
        for l in parts(n-a):
            w=factorial(n)//factorial(a)
            for i in l:w//=factorial(i)
            for i in set(l):w//=factorial(l.count(i))
            out.append((a,l,w*q**(n-a-len(l))))
    return out
@cache
def P(n,q):
    if not n:return (1,)
    z=(0,)
    for a,l,w in flats(n,q):
        k=len(l)
        if k<n:z=add(z,(0,)*(n-k)+P(k,q),w)
    return tuple(z[n-i]-z[i] for i in range((n+1)//2))
@cache
def Q(n,q):
    if not n:return (1,)
    s=(0,)
    for a,l,w in flats(n,q):
        k=len(l)
        if k==n:continue
        term=mul(P(a,q),Q(k,q))
        for i in l:term=mul(term,P(i-1,1))
        s=add(s,term,w*(-1)**(k+n+1))
    return s
@cache
def trees(n,q):
    if not n:return (1,)
    s=(0,)
    for i in range(1,n+1):
        block=[]
        for j in range((i+1)//2):
            val=Fraction(factorial(i-1)*(i-2*j)*i**j,i*2**j*factorial(j))
            assert val.denominator==1
            block.append(val.numerator)
        s=add(s,mul(block,trees(n-i,q)),comb(n-1,i-1)*q**(i-1))
    return s
for n in range(19):
    for q in range(1,n+2):
        assert Q(n,q)==trees(n,q),(n,q,Q(n,q),trees(n,q))
    print(n,Q(n,1),Q(n,2))
