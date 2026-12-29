"""Finite exact test of the log-field derivative on nontrivial graphs and double covers.
The path recursion uses rational magnetizations and log-field derivatives.
No imports beyond the standard library. Run with assertions enabled.
"""
from fractions import Fraction as Q
from itertools import product,combinations
from math import prod
assert __debug__

def enumerate_spins(n,edges,t):
    # One orientation per undirected edge. Global reversal fixes spin 0.
    num=[0]*n
    den=0
    for tail in product((-1,1),repeat=n-1):
        s=(1,)+tail
        weight=prod(t.denominator+t.numerator*s[i]*s[j] for i,j in edges)
        den+=weight
        for i in range(n):num[i]+=s[i]*weight
    return [Q(v,den) for v in num]

def cavity(n,edges,t,reverse=False):
    a=[[] for _ in range(n)]
    for i,j in edges:
        a[i].append(j)
        a[j].append(i)
    for row in a:row.sort(reverse=reverse)
    def visit(i,removed,shifts):
        # Shift fields are integral multiples of K, h is evaluated at 0.
        m=Q()
        for _ in range(abs(shifts[i])):
            y=t if shifts[i]>0 else -t
            m=(m+y)/(1+m*y)
        d=Q(1)
        neigh=[v for v in a[i] if v not in removed]
        for j in neigh:
            sr=shifts.copy()
            for v in neigh:
                sr[v]+=int(neigh.index(v)<neigh.index(j))-int(neigh.index(v)>neigh.index(j))
            x,e=visit(j,removed|{i},sr)
            d+=e*t*(1-x*x)/(1-(t*x)**2)
            m=(m+t*x)/(1+m*t*x)
        return m,d
    m,d=visit(0,set(),[0]*n)
    assert not m
    return d

def cycle(n):return [(i,(i+1)%n) for i in range(n)]
for n,edges in [(3,cycle(3)),(5,cycle(4)+[(2,4)]),(4,list(combinations(range(4),2))),(8,[(x,x|b) for b in (1,2,4) for x in range(8) if not x&b])]:
    for t in (Q(1,5),Q(11,50),Q(3,8)):
        chi=sum(enumerate_spins(n,edges,t))
        for order in [False,True]:assert chi==cavity(n,edges,t,order)
print("24 finite derivative comparisons against spin sums, including the cube, passed.")
count=0
for n,edges in [(3,cycle(3)),(4,cycle(4)),(4,list(combinations(range(4),2)))]:
    t=Q(1,5)
    tau=enumerate_spins(n,edges,t)
    for signs in product((0,1),repeat=len(edges)):
        lift=[(i+n*a,j+n*(a^s)) for (i,j),s in zip(edges,signs) for a in range(2)]
        up=enumerate_spins(2*n,lift,t)
        assert all(up[i]+up[i+n]>=tau[i] for i in range(n))
        if edges==cycle(n) and sum(signs)%2:assert sum(up)-sum(tau)>=t**n
        count+=1
print(count,'double covers passed fibre tests, including nonclosing-cycle gains.')
