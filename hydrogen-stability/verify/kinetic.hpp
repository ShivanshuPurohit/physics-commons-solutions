#pragma once
#include "bounds.hpp"
// Enclose y=r Q and d=y' on the two shooting endpoints and
// for every intermediate central value.
void check_shoot(){
    I h=1./2048;double minMass=100;
    constexpr int pieces=1024;
    for(int i=0;i<pieces;i++){
        I alpha=(417+4*I(i,i+1)/pieces)/100;
        I y=h*alpha-I(0,25)*cube(h),d=alpha-I(0,50)*sq(h),mass=0;
        for(int j=1;j<3*2048;j++){
            I r=h*j,H(0,h.u),v=d+I(-100,100)*H,Y=y+v*H;
            need(Y.l>0);
            I u=Y/(r+H),u43=u*nth(u,3);
            I g=Y*(1-u43),gp=v*(1-7*u43/3)+4*u*u43/3;
            need(mag(g)<100);
            I w=y/r,D=d;
            mass=mass+h*sq(Y);
            d=d+h*y*(1-w*nth(w,3))+.5*sq(h)*gp;
            y=y+h*D+.5*sq(h)*g;
        }
        minMass=min(minMass,(4*pi()*mass).l);

        need(y.l>0&&y.u<.5&&d.u<0);
        if(i==0)need((d+I(19)*y/20).l>0);
        if(i==pieces-1)need((d+y).u<0);
    }
    need(minMass>62);
    std::printf("Gagliardo-Nirenberg mass > 62 (enclosure %.7f)\n",minMass);
}

// Ratios in the two-spin conditional estimate. dyadic constants are
// cross-checked here using the analytical input 2/sqrt(3).
constexpr double KT=2.6085, KG=2.552, KL=2.73, K2=2.95;
void kinetic_inputs(){
    need(cube(I(KT)).u<(cube(I(3)/10)*sq(3*sq(pi()))*3/4).l);
    I beta=I(17)/20,m=(1+beta)/2,c=beta/m;
    need(cube(I(K2)).u<(cube(I(3)/10)*sq(62)/4).l);
    need(cube(I(KT)).u<(cube(I(3)/10)*sq(62)*sq(beta)/4).l);
    I scale=sq(nth(c,3));
    need((KT*m/scale).l>=KG);
    need((KT*(5-3*sq(m)/beta)/(2*scale)).l>=KL);
}

// Qian's square for a single electron. The tangent to -1/sqrt(d^2)
// is an upper bound. Test both ends of the resulting affine function
// of the cosine with the same positive dyadic tangent parameter.
inline I screen(I r){return 1/(1+sq(2*r/3)*(1+r/3));}
inline I single(I r,I a){return sq(a)/2+4*r*((1+r/3)*a+(1+r/2)*sq(a))/9;}
long pair_boxes(I r,I s,int depth){
    I a=screen(r),b=screen(s);
    double x=r.mid(),y=s.mid();
    double t=std::cbrt(a.mid()*b.mid()/(x*y));
    t=min(8.,max(t,1/(x+y)));
    if(x!=y)t=min(t,1/std::abs(x-y));
    need(t>0);
    I base=single(r,a)+single(s,b)-1.5*I(t);
    I u=base+a*b+cube(I(t))*sq(r-s)/2;
    I v=base-a*b+cube(I(t))*sq(r+s)/2;
    if(max(u.u,v.u)<(I(98)/100).l)return 1;
    need(depth<60);
    if(r.u-r.l<s.u-s.l)std::swap(r,s);
    return pair_boxes({r.l,r.mid()},s,depth+1)+pair_boxes({r.mid(),r.u},s,depth+1);
}
void one_electron(){
    for(int i=0;i<8192;i++){
        I r=I(i,i+1)/256;
        need(single(r,screen(r)).u<(I(9)/10).l);
    }
    std::printf("one-electron pair < 0.98 (%ld boxes)\n",pair_boxes({0,32},{0,32},0));
}
