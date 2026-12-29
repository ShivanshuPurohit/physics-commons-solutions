# numerical check of the formal statements for local clocks: waves, gradient sum, mean square of the passed energy
import numpy as np, sys
rng=np.random.default_rng(3)
def strikes(L,kind):
    if kind=='rand': return rng.uniform(0.001,.999,L)
    if kind=='up': return (np.arange(L)+.5)/L
    if kind=='down': return (np.arange(L)[::-1]+.5)/L
    if kind=='alt': return np.where(np.arange(L)%2==0,.25,.75)+rng.uniform(-.01,.01,L)
    if kind=='tent': a=np.abs(np.arange(L)-L/2+.3); return (a-a.min()+.5)/(a.max()-a.min()+1)
def order(t,s):   # contacts up to time s in time order
    ev=[(t[x]+n,x) for x in range(len(t)) for n in range(int(s)+2) if t[x]+n<=s]; ev.sort(); return [x for _,x in ev]
def legal(t,l):
    L=len(t); n=np.zeros(L,int)
    for x in l:
        for y in ((x+1)%L,(x-1)%L):
            if not (t[y]+n[y]-1<t[x]+n[x]<t[y]+n[y]): return False,n
        n[x]+=1
    return True,n
def wave_err(L,N,t,s,j):
    sg=(N-1)/(2*N); D=(N-1)/(2*(N+1)); l=order(t,s); ok,n=legal(t,l); assert ok and max(abs(n-s))<=1
    f=np.exp(2j*np.pi*j*np.arange(L)/L); w=f.copy(); g=0.
    for x in reversed(l):
        y=(x+1)%L; g+=abs(f[x]-f[y])**2; a,b=f[x],f[y]; f[x]=(1-sg)*a+sg*b; f[y]=sg*a+(1-sg)*b
    return L*np.max(abs(f-np.exp(-4*np.pi**2*j*j*D*2*s/L**2)*w)), g/L
def gk(L,N,t,s):
    # exact second moments: c_x = E[S e_x], T=1
    sg=(N-1)/(2*N); D=(N-1)/(2*(N+1)); l=order(t,s); c=np.zeros(L); S2=0.
    for x in l:
        y=(x+1)%L; S2+=2*sg+2*sg*(c[x]-c[y]); a,b=c[x],c[y]; c[x]=(1-sg)*a+sg*b-sg; c[y]=sg*a+(1-sg)*b+sg
    M=len(l); return S2-4*D*M, abs(S2-4*D*M)/np.sqrt(L*M)
for kind in ('rand','up','down','alt','tent'):
    for L,N in ((5,2),(16,3),(33,2),(64,5)):
        t=strikes(L,kind); r=[wave_err(L,N,t.copy(),s,j) for s in (0.,.7,L*L/8,L*L/2) for j in (1,-3)]
        q=[gk(L,N,t,s) for s in (.9,5.3,L*L/8,L*L/2)]
        print("%-5s L=%3d N=%d  wave L*err max %.2f  grad/L max %.2f   GK diff %s  /sqrt(LM) max %.3f"%(kind,L,N,max(a for a,_ in r),max(b for _,b in r),' '.join('%.2f'%a for a,_ in q),max(b for _,b in q)))
