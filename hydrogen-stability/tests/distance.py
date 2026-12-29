"""Diagnostic integration via the volume of intersection of balls."""
import sys
from decimal import Decimal as D, getcontext
from pathlib import Path
from functools import lru_cache
import math,time
getcontext().prec=64
Z=D(0); one=D(1)
pi=D("3.14159265358979323846264338327950288419716939937510582097494459")
def nodes(n):
 def eval(x):
    u,v=one,x
    for j in range(2,n+1):u,v=v,((2*j-1)*x*v-(j-1)*u)/j
    return v,n*(u-x*v)/(1-x*x)
 for j in range(n):
    x=D(math.cos(math.pi*(j+.75)/(n+.5)))
    for k in range(7):
        y,p=eval(x);x-=y/p
    y,p=eval(x)
    yield (x+1)/2,1/((1-x*x)*p*p)
def ball(r):return 4*pi*r**3/3
def overlap(a,b,d):
    if a==0 or b==0 or d>=a+b:return Z
    if d<=abs(a-b):return ball(min(a,b))
    return pi*(a+b-d)**2*(d*d+2*d*(a+b)-3*(a-b)**2)/(12*d)
@lru_cache(None)
def params(row,t):
    a,l,k=map(lambda x:D(float(x)),Path("verify/profiles/"+row+".txt").read_text().split()[4:7])
    B=k*l**(D(2)/3)*t*t
    if not t:return a,l,B,2*a
    left,right=Z,2*a
    for _ in range(230):
        d=(left+right)/2
        if 3*S(d,a)>10*B:left=d
        else:right=d
    return a,l,B,right
def S(d,a):return 1/d-6/(5*a)+d**2/(2*a**3)-3*d**3/(16*a**4)+d**5/(160*a**6)
def integrate(row,lo,hi,alo,ahi,t,Q):
    a,l,B,edge=params(row,t)
    if lo-ahi>=2*a:return Z,Z
    knots={Z,2*a,edge}
    for x in [lo,hi]:
     for y in [alo,ahi]:
        knots.add(min(x+y,2*a));knots.add(min(abs(x-y),2*a))
    knots=sorted(knots)
    iq,ih=Z,Z
    for a0,a1 in zip(knots,knots[1:]):
        if a1<=lo-ahi or a0>=hi+ahi:continue
        for x,q in Q:
            v=q*(a1-a0);d=a0+x*(a1-a0)
            if a0==edge:
                d=a0+x*x*(a1-a0);v*=2*x
            volume=overlap(hi,ahi,d)-overlap(hi,alo,d)-overlap(lo,ahi,d)+overlap(lo,alo,d)
            val=S(d,a); u=max(Z,one-3*val/(10*B)) if B else Z
            v*=d*d*volume
            w=u*u.sqrt()
            iq+=v*(val-(2*l*B/3)*(1-u*w))
            ih+=v*(val-(10*l*B/9)*(1-w))
    norm=4*pi/((ball(hi)-ball(lo))*(ball(ahi)-ball(alo)))
    return norm*iq,norm*ih
def main():
    start=time.time()
    N=0;exact=0;err=0;seen=set()
    A=list(nodes(22));B=list(nodes(54))
    for line in sorted(set(sys.stdin.read().splitlines())):
        row,i,j,k,*values=line.split()
        seen.add(row)
        *args,ql,qu,hl,hu=map(lambda y:D(float(y)),values)
        if len(args)!=5:raise ValueError(line)
        p,h=integrate(row,*args,A)
        N+=1
        if p==0:exact+=1
        if not ql<=p<=qu or not hl<=h<=hu:
            p,h=integrate(row,*args,B)
            if not ql<=p<=qu or not hl<=h<=hu:
                print('discrepancy',line,float(p),float(h),flush=True);err+=1
        if N%200==0:print(N,'running',round(time.time()-start,1),flush=True)
    print(N,'distinct distance integrals',exact,'zero',err,'discrepancies',flush=True)
    assert len(seen)==13 and N>=5000 and not err
main()
