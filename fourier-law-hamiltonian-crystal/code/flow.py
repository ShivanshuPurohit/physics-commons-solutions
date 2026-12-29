# Hamilton's equations of the pair energy, integrated exactly along the squares, against the contact rule (phases included).
# Pair energy: -(2 pi/N) m_c V_N  (unit time), then -6 pi V_1 (unit time), V_n=s*min(u(1-u),{nr}(1-{nr})); form 2 pi dphi^dJ.
from fractions import Fraction as F
import random
random.seed(7)
def side_flow(X,Y,turns):              # clockwise run round the square of half side mu; returns new point, integral of u dr' where u=Y+1/2, dr'=dX, and the time
    mu=max(abs(X),abs(Y)); left=F(turns)*2*mu; Int=F(0)
    if mu==0: return X,Y,Int
    while left>0:
        if Y==mu and X<mu:  step=min(left,mu-X); Int+=(Y+F(1,2))*step; X+=step
        elif X==mu and Y>-mu: step=min(left,Y+mu); Y-=step
        elif Y==-mu and X>-mu: step=min(left,X+mu); Int-=(Y+F(1,2))*step; X-=step
        else: step=min(left,mu-Y); Y+=step
        left-=step
    return X,Y,Int
def flow(r,u,N,m):                     # returns r',u', change of phi_y (turns) = integral f/(2 pi) dt - integral u dr
    c=int(N*r); X=N*r-c-F(1,2); Y=u-F(1,2); mu=max(abs(X),abs(Y)); mc=m[c]
    dphi=-F(mc,N)*(F(1,4)-mu*mu); X,Y,I=side_flow(X,Y,mc); dphi-=I/N
    r1=(X+F(1,2)+c)/N; u1=Y+F(1,2)
    X=r1-F(1,2); Y=u1-F(1,2); mu=max(abs(X),abs(Y)); dphi-=3*(F(1,4)-mu*mu); X,Y,I=side_flow(X,Y,3); dphi-=I
    return X+F(1,2),Y+F(1,2),dphi
bad=0
for N in (2,3,4,5,7):
    for kind in ('plain','covering'):
        if kind=='covering' and N%2==0: continue
        m=[1]*N if kind=='plain' else [2*c*c+2*c+1 for c in range(N)]
        for _ in range(3000):
            q=10**6+3; r=F(random.randrange(1,q),q); u=F(random.randrange(1,q),q); c=int(N*r)
            al=F(c*(c+1),N) if kind=='plain' else F(c*(c+1),2*N)
            R,W,dp=flow(r,u,N,m); ok=(R==N*r-c) and (W==(u+c)/N) and ((dp-(-c*r+al)).denominator==1)
            bad+=not ok
        # jump of phi_y' at the arcs' ends
        g=lambda r,c:-c*r+(F(c*(c+1),N) if kind=='plain' else F(c*(c+1),2*N))
        print(N,kind,'mismatches',bad,'jumps of phi_y at r=c/N:',[str((g(F(c,N),c%N) if c<N else g(F(0),0))%1-(g(F(c,N),c-1))%1) for c in range(1,N+1)])
# two dual particles: exact kernel, source, gain of |R|
for N in range(2,9):
    E=lambda f:sum(F(f(c)) for c in range(N))/N
    vr=F(N*N-1,3*N*N); same=(E(lambda c:(1+c)**2)/N**2,E(lambda c:c*(1+c))/N**2,E(lambda c:c*c)/N**2)
    opp=(2*E(lambda c:(1+c)*(N-1-c))/N**2,E(lambda c:(1+c)*(N-c)+c*(N-1-c))/N**2,2*E(lambda c:c*(N-c))/N**2)
    sg=F(N-1,2*N); lam=sg/(2*(1-sg)); assert sum(same)==1==sum(opp) and same[1]==vr and opp[0]==vr==opp[2]
    # source of F-g(x)g(y): h=(p,q)
    p,q=F(3,7),F(-2,5); v=F(N*N-1,12*N*N); Px=(1-sg)*p+sg*q; Py=(1-sg)*q+sg*p
    assert same[0]*p*p+same[1]*p*q+same[2]*q*q-Px*Px==v*(p-q)**2 and opp[0]*p*p+opp[1]*p*q+opp[2]*q*q-Px*Py==v*(p-q)**2
    gain_same=vr*(1+2*lam); gain_opp=(1-2*vr)*(1+2*lam)-(1-2*lam); assert gain_opp>=0 and lam==F(N-1,2*(N+1)); print('N',N,'sigma',sg,'lambda',lam,'gain same',gain_same,'opposite',gain_opp)
