# exact checks (fractions) of the new formulas in Sections 2, 7 and 8
from fractions import Fraction as F
import random, itertools
random.seed(5)
# 1. phase constant of a pulse, by exact integration round the square in side pieces
def pulse(n,m,X,Y):           # returns new X,Y and change of n*phi_y in one unit of time, rotating frame
    t=F(0); dphi=F(0); steps=0
    while t<1:
        steps+=1
        if abs(Y)>abs(X) or (abs(X)==abs(Y) and X*Y>0 and True and abs(Y)==abs(X) and ((Y>0 and X<0) or (Y<0 and X>0))):  # upper or lower sector
            sp=2*m*Y; target=abs(Y)*(1 if Y>0 else -1); dt=min((target-X)/sp,1-t); dphi+=dt*(-F(m,4)-m*(Y+Y*Y)); X+=sp*dt
        elif abs(X)>abs(Y) or X*Y>0:   # right or left sector
            sp=-2*m*X; target=-X; dt=min((target-Y)/sp,1-t); dphi+=dt*(-F(m,4)+m*X*X); Y+=sp*dt
        else:                          # corner with X*Y<0 belongs to the upper/lower sector
            sp=2*m*Y; target=abs(Y)*(1 if Y>0 else -1); dt=min((target-X)/sp,1-t); dphi+=dt*(-F(m,4)-m*(Y+Y*Y)); X+=sp*dt
        t+=dt
    return X,Y,dphi
bad=0
for _ in range(400):
    N=random.randint(2,6); c=random.randrange(N); m=random.choice((1,5,9)); f=F(random.randrange(1,997),997); u=F(random.randrange(1,991),991)
    if f==u or f==1-u or f==F(1,2) and u==F(1,2): continue
    r=(c+f)/N; X=f-F(1,2); Y=u-F(1,2)
    X1,Y1,d1=pulse(N,m,X,Y); assert (X1,Y1)==(Y,-X); d1/=N
    assert d1==F(1-m,4*N)-u*(1-f)/N
    r1=(c+X1+F(1,2))/N; u1=Y1+F(1,2); X2,Y2,d2=pulse(1,3,r1-F(1,2),u1-F(1,2)); assert d2==r1*u1-1
    assert X2+F(1,2)==(N*r)%1 and Y2+F(1,2)==(u+c)/N and d1+d2==-c*r+F((2*c+1)**2-m,4*N)-1
print("phase formula: ok")
# 2. passed energy: (1+2 lam)(q - sig delta) and the mean square 4 lam
for N in range(2,12):
    sg=F(N-1,2*N); lam=F(N-1,2*(N+1)); mc=F(N-1,2)
    for _ in range(5):
        i,j=F(random.randrange(1,99)),F(random.randrange(1,99))
        for c in range(N):
            q=i-(i+c*(i+j))/N; d=i-j; assert q==sg*d-(c-mc)/N*(i+j) and q-lam*(2*d-2*q)==(1+2*lam)*(q-sg*d)
    var=sum((c-mc)**2 for c in range(N))/N/N**2; assert (1+2*lam)**2*var*6==4*lam and 2*sg**2+6*var==2*sg
print("martingale: ok")
# 3. ages: numbers, beta, eta, increments and distance from 2t
for L in range(3,9):
    for _ in range(60):
        t=[F(random.randrange(1000),1000) for _ in range(L)]
        if any(t[x]==t[(x+1)%L] for x in range(L)): continue
        vs=[1 if t[x]<t[(x+1)%L] else -1 for x in range(L)]; eta=-F(sum(vs),2*L); b=[F(0)]
        for x in range(L-1): b.append(b[-1]+vs[x]+2*eta)
        assert b[-1]+vs[-1]+2*eta==0 and max(map(abs,b))<=L and abs(eta)<=F(1,2)
        N=random.randint(2,5); lam=F(N-1,2*(N+1)); sg=F(N-1,2*N)
        ev=sorted((n+t[x],x,n) for x in range(L) for n in range(-2,6)); last=[None]*L; done=0
        for r,x,n in ev:
            y=(x+1)%L; al=2*n+b[x]
            A=al+2*eta*lam; Ay=al+2*eta*(1-lam)
            if last[x] and last[y]:
                (Ax0,sx),(Ay0,sy)=last[x],last[y]
                assert sx==-1 and sy==1            # last partners x-1 and x+2
                assert Ax0-A==-1+2*eta*(-2*lam) and Ay0-A==-1+2*eta*1            # walker ends at x: stays / came from x+1
                assert Ay0-Ay==-1+2*eta*(2*lam) and Ax0-Ay==-1+2*eta*(-1)
                assert (1-sg)*Ax0+sg*Ay0==A-1 and (1-sg)*Ay0+sg*Ax0==Ay-1; done+=1
            last[x]=(A,1); last[y]=(Ay,-1); assert abs(A-2*r)<=L+3 and abs(Ay-2*r)<=L+3
        assert done
print("ages: ok")
