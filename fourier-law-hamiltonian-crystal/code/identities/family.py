# contact rule for pair energies V=J_+ (1-A)/4, A=area inside the level curve of a function with the symmetry of the square. Test with F=cos(pi X)cos(pi Y).
import math,random
from math import cos,sin,pi
random.seed(3)
def ellK(m):                      # complete elliptic integral, parameter m, by the arithmetic-geometric mean
    a,b=1.0,math.sqrt(1-m)
    for _ in range(12): a,b=(a+b)/2,math.sqrt(a*b)
    return pi/(2*a)
def quarter(X,Y,q,n):             # flow of (q/4)A in unit time for |quarter turns|=q, with the change of n*phi_y = int[-(q/4)(1-A)-(Y+1/2)X'] dt
    k=cos(pi*X)*cos(pi*Y); T=4*ellK(1-k*k)/pi**2     # period of the flow X'=-dF/dY.. of F: T=(4/pi^2) K(1-k^2)
    A=area(k); M=600*q; h=T*q/4/M; I=0.0
    f=lambda x,y:(pi*cos(pi*x)*sin(pi*y),-pi*sin(pi*x)*cos(pi*y))   # clockwise
    for _ in range(M):
        a=f(X,Y); b=f(X+h/2*a[0],Y+h/2*a[1]); c=f(X+h/2*b[0],Y+h/2*b[1]); d=f(X+h*c[0],Y+h*c[1])
        X1=X+h/6*(a[0]+2*b[0]+2*c[0]+d[0]); Y1=Y+h/6*(a[1]+2*b[1]+2*c[1]+d[1])
        m0=Y; m1=Y+h/2*(a[1]+b[1])/2; I+=h/6*((Y+.5)*a[0]+2*(Y+h/2*a[1]+.5)*b[0]+2*(Y+h/2*b[1]+.5)*c[0]+(Y+h*c[1]+.5)*d[0]); X,Y=X1,Y1
    return X,Y,-(q/4)*(1-A)-I
def area(k):                      # 4*int_0^{x0} acos(k/cos(pi x))/pi dx with cos(pi x0)=k, substitution x=x0 sin(t)
    x0=math.acos(k)/pi; n=4000; s=0
    for i in range(n):
        t=(i+.5)*pi/2/n; x=x0*sin(t); v=min(1.0,k/cos(pi*x)); s+=math.acos(v)/pi*x0*cos(t)
    return 4*s*pi/2/n
worst=[0,0,0]
for _ in range(25):
    N=random.randint(2,5); c=random.randrange(N); mc=random.choice((1,5)); w,u=random.uniform(.02,.98),random.uniform(.02,.98); r=(c+w)/N
    X,Y,p=quarter(w-.5,u-.5,mc,N); p/=N; r1=(c+X+.5)/N; u1=Y+.5
    X,Y,p2=quarter(r1-.5,u1-.5,3,1)
    e=(p+p2+c*r-((2*c+1)**2-mc)/4/N+.5)%1-.5
    for i,v in enumerate((X+.5-w,Y+.5-(u+c)/N,e)): worst[i]=max(worst[i],abs(v))
print("largest errors: r %.1e, u %.1e, phi_y %.1e"%tuple(worst))
