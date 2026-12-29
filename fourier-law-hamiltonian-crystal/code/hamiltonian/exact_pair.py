# Exact rational integration of Hamilton's equations of one pair, written from (V),(H) only.
# H_pair = -[ (2pi/N) m_c g(t) V_N + 6 pi g'(t) V_1 + pi b g''(t) s^2 ],  form 2 pi dphi^dJ.
# With s=Jx+Jy, u=Jx/s, r=phx-phy, f={n r}:  V_n = s*min(u(1-u), f(1-f)).
# 2 pi phi_y' = dH/dJy ,  2 pi phi_x' = dH/dJx , 2 pi Jx' = -dH/dphx.
# Region A (u(1-u)<f(1-f)):  V_n = Jx Jy/s : dV/dJx=(Jy/s)^2, dV/dJy=(Jx/s)^2, dV/dphi=0
# Region B (f(1-f)<u(1-u)):  V_n = s f(1-f): dV/dJx=dV/dJy=f(1-f), dV/dphx = s n (1-2f) = -dV/dphy
from fractions import Fraction as F
import random, sys
def frac(q): return q-(q.numerator//q.denominator)
def pulse(phx,phy,Jx,Jy,n,A):
    """unit pulse of the energy  -2 pi A V_n ; phases are kept as real lifts"""
    s=Jx+Jy; t=F(1); nr=n*(phx-phy); arc=nr.numerator//nr.denominator
    steps=0
    while t>0:
        steps+=1
        f=n*(phx-phy)-arc; u=Jx/s
        assert 0<=f<=1
        a=u*(1-u); b=f*(1-f)
        if f==F(1,2) and u==F(1,2):      # critical point: grad = value only
            phx-=A*F(1,4)*t; phy-=A*F(1,4)*t; break
        # direction test on the diagonal
        if a<b or (a==b and (1-2*f)*(1-2*u)<0): reg='A'
        else: reg='B'
        if reg=='A':
            vx=-A*(1-u)**2; vy=-A*u**2          # phases move
            vf=n*(vx-vy)
            # leaves region A when f=u or f=1-u, in the direction of vf
            targets=[q for q in (u,1-u) if (q-f)*vf>0]
            dt=min([(q-f)/vf for q in targets]+[t])
            phx+=vx*dt; phy+=vy*dt
        else:
            vJ=A*s*n*(1-2*f)                    # 2 pi Jx' = -dH/dphx = 2 pi A s n (1-2f)
            vp=-A*b
            targets=[q for q in (f,1-f) if (q-u)*vJ>0]
            dt=min([(q-u)*s/vJ for q in targets]+[t])
            Jx+=vJ*dt; Jy-=vJ*dt; phx+=vp*dt; phy+=vp*dt
        t-=dt
    return phx,phy,Jx,Jy
def slot(phx,phy,Jx,Jy,N,m,b):
    r=frac(phx-phy); c=(N*r).numerator//(N*r).denominator
    phx,phy,Jx,Jy=pulse(phx,phy,Jx,Jy,N,F(m[c],N))
    phx,phy,Jx,Jy=pulse(phx,phy,Jx,Jy,1,F(3))
    s=Jx+Jy
    return phx-b*s,phy-b*s,Jx,Jy
def rule(phx,phy,Jx,Jy,N,m,b):
    r=frac(phx-phy); c=(N*r).numerator//(N*r).denominator; s=Jx+Jy
    al=F((2*c+1)**2-m[c],4*N)
    Jxp=(Jx+c*s)/N; py=phy-c*r+al-b*s
    return py+N*r,py,Jxp,s-Jxp
rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
tot=0;bad=0;badsane=0;sane=0
for N in range(2,9):
    for trial in range(1500):
        half=[rnd.choice([1,5,9,13]) for _ in range((N+1)//2)]
        m=[half[min(c,N-1-c)] for c in range(N)]
        q=rnd.choice([7,64,97,1000003])
        phx=F(rnd.randrange(1,10*q),q*3+1); phy=F(rnd.randrange(1,10*q),q*2+1)
        Jx=F(rnd.randrange(1,q),q+2); Jy=F(rnd.randrange(1,q),q+5)
        b=F(rnd.randrange(0,20),7)
        r=frac(phx-phy)
        if (N*r).denominator==1: continue
        A=slot(phx,phy,Jx,Jy,N,m,b); B=rule(phx,phy,Jx,Jy,N,m,b)
        tot+=1
        ok=A[2]==B[2] and A[3]==B[3] and frac(A[0]-B[0])==0 and frac(A[1]-B[1])==0
        if not ok:
            bad+=1
            if bad<5: print('MISMATCH',N,m,A,B)
        # power of the test: a wrong number of sides must be detected
        m2=[x+2 for x in m]
        A2=slot(phx,phy,Jx,Jy,N,m2,b); B2=rule(phx,phy,Jx,Jy,N,m2,b); sane+=1
        if A2[2]==B2[2] and frac(A2[1]-B2[1])==0: badsane+=1
print('exact comparisons',tot,'mismatches',bad,'| wrong m (m+2): cases',sane,'of which rule still matched',badsane)
