"""Exact constants in Sections 2–5. Python 3.10+ standard library."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
assert __debug__
def C(b,t):return 1+b*t/(1-(b-1)*t)
def coefficient(b,t):
    # atanh(t) <= t/(1-t^2)
    return 2*C(b,t)*(1+2*b*t/(1-t*t))*Q(b,b-1)/(1-(b-1)*t)**2
u=Q(11,50)
c=Q(201,200)
r=Q(32,25)
z=c*u
v=r/c
assert 4*z<1 and 4-3*v>0 and 2*(4-3*v)*z<1
test=v*(1-z+(4-3*v)*z*z)
assert test>1 and 1-z+(4-4*v)*z*z>Q(1,2) and 4-4*v<0
assert coefficient(5,u)<7000
# l^2 c^(-l) <= (1-c^(-1/2))^(-2) < 500^2
assert c*Q(499,500)**2>1
assert 2*7000*250000*16*c**4<10**11
print('Radial test > 1:',test)
print('Bound on the prefactor in (6), b=5:',coefficient(5,u))
print('Combined prefactor < 10^11:',2*7000*250000*16*c**4)
N=300
ratio=2*(3/r**4)**N/(10**11*5**5)
assert ratio>Q(195,100) and 3>r**4
print('Certified lower bound on the ratio of next-level gain to one loss at N=300: 1.95')
assert C(5,Q(1,5))==6 and Q(1,5)+Q(1,72*6)<u
t=Q(1,5)
assert 4*N+4==1204
# The interval scale uses L=1204. The response needed anywhere in that
# interval is strictly less than one first-level change below the maximum.
width=t**1204/(72*6)
assert C(5,Q(21,100))<8 and t+width<Q(21,100)
assert 8*8*5*width < t**(4*N+4)
g=4*(N+1)+4
assert 2*603+1 < g == 1208 and g-1 == 1207
print('First-level exclusion passes the scalar test, with girth cutoff',g)
assert t**1209/(1-t*t) < t**1208 < width
S=sum(t**(2*j+1)/(2*j+1) for j in range(604))
q=S+t**1208
assert q>S+t**1209/(1-t*t) and q<S+width
assert width>Q(1,10**845)
assert Q(1,10**845)<q-S-t**1209/(1-t*t) and q-S<Q(1,10**844)
print('10^(-845) < q - atanh(1/5) < 10^(-844), strictly inside (1).')
print('Reduced numerator/denominator lengths:',len(str(q.numerator)),len(str(q.denominator)))
Path('rational.txt').write_text(str(q)+'\n')
assert Q(Path('rational.txt').read_text().strip())==q
u=Q(3,8)
assert coefficient(3,u)<1000
assert 3*u*u*sum((2*u)**j for j in range(4))==Q(4725,4096)>1
print('Bound on the prefactor in (6), b=3:',coefficient(3,u))
# Independent formal check of the radial recurrence. Count NB words by reduced position and last label.
# Each move is its own inverse. Label 4 is the toggle.
def walks(k):
    states={((),-1):1}
    totals=[{():1}]
    for _ in range(k):
        new={}
        for (pt,last),mass in states.items():
            for a in range(5):
                if a==last:continue
                q=pt if a==4 else pt[:-1] if pt and pt[-1]==a else pt+(a,)
                new[q,a]=new.get((q,a),0)+mass
        states=new
        level={}
        for (pos,last),mass in new.items():level[pos]=level.get(pos,0)+mass
        totals.append(level)
    return totals
# For dist>0, (A+I)f = f(dist-1) + 3f(dist+1) + f(dist).
w=walks(9)
for i,layer in enumerate(w):
    g=lambda j,k:w[j].get(tuple(a%2 for a in range(k)),0) if j>=0 else 0
    assert sum(layer.values())==(5*4**(i-1) if i else 1)
    for pos,mult in layer.items():assert mult==g(i,len(pos))
    for k in range(i+1):
        rhs=(int(i==0)-int(i==2))*int(k==0)
        val=g(i,k)-g(i-1,k)+4*g(i-2,k)
        val-=g(i-1,k-1)+3*g(i-1,k+1) if k else 4*g(i-1,1)
        assert val==rhs
print('All nonbacktracking radial recurrence checks through length 9 passed.')
