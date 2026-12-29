#pragma once
#include "bounds.hpp"

inline I logplus(I x){
    if(x.u<=1)return 0;
    I u=positive((x-1)/(x+1)),y=sq(u),p=u,v=0;
    need(y.u<.64);
    for(int j=1;j<=35;j+=2){ v=v+p/j; p=p*y; }
    return 2*(v+I(0,(p/(37*(1-y))).u));
}

inline I twofifths(I x){return nth(sq(x),5);}
inline I fivefourths(I x){return x*nth(x,4);}

// Uniform local price of replacing k by k0. D is the dimensionless
// constant in the integrated derivative estimate.
inline void check_D(){
    I D=I(1545)/1000;
    I u=I(1)/1000;
    need((I(10)/3*pi()*cube(root(I(15)/8))*root(u)).u<(sq(D)*root(D)).l);
    need(ballvol(2).u<(sq(4*I(D))*root(4*I(D))).l);
    vector<I> w,dv;
    double r=0;
    while(r<2){
        double y=r==0?1.e-7:r*1.002;
        dv.push_back(ballvol(y)-ballvol(r));
        w.push_back(r==0?I(1.e8):rS(r,1)/r);
        r=y;
    }
    double best=0;
    for(double x=u.l;x<4;x*=1.002){
        I value=0;
        for(size_t i=0;i<w.size();i++){
            I v=I(x*1.002)*w[i],s=positive(1-v);
            I d=positive(1-s*root(s)*(1+1.5*v));
            value=value+dv[i]*sq(d)*root(d);
        }
        best=max(best,(twofifths(value)/x).u);
    }
    need(best<=D.l);
    std::printf("local derivative constant <= %.8g (middle interval %.8g)\n",D.u,best);
}

// Return upper bounds for the overlap convolutions in units a=1.
// The grid step is dyadic. For 0 < r <= s the inner s integral is away
// from zero, while its length is at most 2r even in the first r cell.
struct Convolution{
    static constexpr int N=2048;
    vector<I> v,u,pre;
    bool high;
    Convolution(bool high):v(2*N),u(2*N),pre(2*N+1),high(high){
        for(int j=0;j<2*N;j++){
            I r=I(double(j)/N),y=I(double(j+1)/N),G=positive(rS(r,1));
            I g=high?sq(G)*root(G):fivefourths(G);
            I e=high?2*(root(y)-root(r)):I(4)/7*(nth(powi(y,7),4)-nth(positive(powi(r,7)),4));
            u[j]=e*g;
            if(j==0)continue;
            v[j]=high?g/(r*root(r)):g/nth(r,4);
            pre[j+1]=pre[j]+v[j]/N;
        }
    }
    I at(int k)const{
        I sum=0;
        for(int j=0;j<2*N;j++){
            int l=max({j,k-j-1,k/2}),h=min(2*N,k+j+1);
            if(h<=l)continue;
            I value=2*u[j]*v[l];
            if(j>0)value=I(0,min(value.u,(v[j]*(pre[h]-pre[l])/N).u));
            sum=sum+value;
        }
        return (4*pi()*N/k)*sum;
    }
};

inline double pair_loss(XC c,I M,I kmin,I kmax,I excess){
    Convolution p(false),q(true);
    I pref=I(9)/80*nth(c.lambda,3)*nth(M,5);
    // By Cauchy-Schwarz the 5/4 convolution never exceeds its value at zero.
    I small=pref*sq(nth(sq(8*pi()*root(2*c.a)),5))/kmin;
    double penalty=0;
    for(int i=0;i<4*p.N;i+=4){
        I d=I(i+4)/p.N;
        I bound=small;
        if(i>=48){
            I integrated=root(c.a)*p.at(i)/fivefourths(kmax)+root(positive(q.at(i)*excess))/c.a;
            bound=pref*sq(twofifths(positive(integrated)));
        }
        penalty=max(penalty,(bound-rS(d,1)/(d*c.a)).u);
    }
    return penalty;
}
