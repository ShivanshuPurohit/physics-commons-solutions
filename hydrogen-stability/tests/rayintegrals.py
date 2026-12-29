"""Test the pressure at mesh rays and interpolated terminal fluxes."""
import re
import sys
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss
X,W=leggauss(8); X=.5*(X+1); W=W*.5
def direct(row,r,w):
    data=np.fromstring(Path('verify/profiles/'+row+'.txt').read_text(),sep=' ')
    n,p,A,B,a,ld,k0,K,M,mu,th=data[:11]
    kg,kl=(2.552,2.73) if n==3 else (K,K)
    h=np.interp(r,[0,.13,.26,.39,.52,.65,.8,1],data[11:19])
    g=np.interp(r,np.arange(121)*.04,np.r_[1,data[19:]])
    step=np.diff(r)
    P=g[:-1]-r[:-1]*np.diff(g)/step
    D=((1-P[1:])**2*.5*step[1:]/(r[1:-1]*r[2:])).sum()+(.5-g[-1])/r[-1]
    z=r[:-1,None]+X[None,:]*step[:,None]
    def inside(v):
        return v[:-1,None]+np.diff(v)[:,None]*X[None,:],(np.diff(v)/step)[:,None]
    H,dH=inside(h);G,_=inside(g);Y,dY=inside(w)
    k=th*kg*H**(10/3);f=(5*ld**(2/3)-2*ld**(5/3))/3
    loss=.1545*ld*(a*M**3)**.2*np.maximum(0,np.log(k0/k))
    c=k*kl/kg*f-B
    y=(G-Y)/z-mu-.5*dY+loss+.5*(th*dH*dH+(Y-th*H*dH)**2/(1-th*H**2))
    t=(4*A+np.sqrt(np.maximum(0,16*A*A+60*y*c)))/(10*c)
    pressure=np.maximum(0,t**3*(y+t*(A-c*t)))
    return D+4*np.pi*(((pressure*z*z)@W)*step).sum()
def run(inp):
    report=Path('evidence/clang.log').read_text()
    pattern=r'Trial (\w+)[^\n]+\n[^\n]+\nrays [^ ]+ ([^ ]+)'
    infinite={name:float(v) for name,v in re.findall(pattern,report)}
    todo=set(infinite)
    assert len(todo)==13
    while todo:
        row,n=inp.readline().split();r=np.fromstring(inp.readline(),sep=' ');assert len(r)==int(n)+1
        todo.remove(row)
        rays={}
        for _ in range(int(inp.readline())):
            data=np.fromstring(inp.readline(),sep=' ');j=int(data[0]);assert len(data)==j+4
            rays[j]=(data[1],data[2],data[3:])
        assert int(n) in rays
        gaps=[];interpolated=[]
        for j,(c,e,w) in rays.items():
            exact=direct(row,r[:j+1],w)
            if j==int(n):
                # At infinity the entire subtracted field tail disappears.
                g_end=float(Path('verify/profiles/'+row+'.txt').read_text().split()[-1])
                large=exact+g_end**2/(2*r[-1])
                assert large<=infinite[row]+1e-10
                print(row,'infinite margin',infinite[row]-large)
            gaps.append(c-exact)
            if j+1 not in rays:continue
            cc,ee,ww=rays[j+1]
            for s in [.003,.1,.5,.8,.994]:
                R=(1-s)*r[j]+s*r[j+1]
                z=np.r_[r[:j+1],R];v=np.r_[(1-s)*w+s*ww[:-1],0.]
                expected=(1-s)*c+s*(cc+ee)
                interpolated.append(expected-direct(row,z,v))
        print(row,'mesh',len(gaps),'min margin',min(gaps),'interpolated',len(interpolated),'min margin',min(interpolated))
        assert min(gaps)>-1.e-11 and min(interpolated)>-1.e-11

run(sys.stdin)
