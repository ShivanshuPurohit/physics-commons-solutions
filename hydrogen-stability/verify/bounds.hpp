#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <source_location>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
using std::vector;
using std::min;
using std::max;
#ifdef __FAST_MATH__
#error "Interval arithmetic requires strict floating-point operations"
#endif
// Binary64 intervals. Compile with -ffp-contract=off, no fast-math.
// Abnormal input and a change of rounding assumptions must fail closed.
inline void need(bool b, std::source_location loc=std::source_location::current()) { if(!b) { std::fprintf(stderr,"bound check failed at %s:%d\n",loc.file_name(),int(loc.line())); std::abort(); } }
inline double up(double x) {
    auto b=std::bit_cast<std::uint64_t>(x);
    if (!(std::abs(x)<1.e280)) std::abort();
    return x==0 ? 0x1p-1074 : std::bit_cast<double>(b+(x>0?1:-1));
}
inline double dn(double x){return -up(-x);}
struct I {
    double l,u;
    I():l(0),u(0){}
    I(double x):l(x),u(x){}
    I(double a,double b):l(a),u(b){need(a<=b);}
    double mid() const {return (l+u)*.5;}
};
inline I operator-(I a){return {-a.u,-a.l};}
#ifdef HYDROGEN_MPFR
#include "mpfr_arithmetic.hpp"
#else
inline I operator+(I a,I b){return {dn(a.l+b.l),up(a.u+b.u)};}
inline I operator-(I a,I b){return {dn(a.l-b.u),up(a.u-b.l)};}
inline I operator*(I a,I b){
    double p=a.l*b.l,q=a.l*b.u,r=a.u*b.l,s=a.u*b.u;
    return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};
}
inline I operator/(I a,I b){need(b.l>0);return a*I(dn(1/b.u),up(1/b.l));}
#endif
inline I positive(I x){return {max(0.,x.l),max(0.,x.u)};}
inline I sq(I a){ I x=a*a;return positive(x); }
inline I cube(I a){return a*a*a;}
inline double mag(I a){return max(std::abs(a.l),std::abs(a.u));}
inline I powi(I x,int n){I v=1;for(;n>0;n>>=1,x=x*x)if(n&1)v=v*x;return v;}
#ifndef HYDROGEN_MPFR
inline I root(I a){need(a.l>=0);return {max(0.,dn(std::sqrt(a.l))),up(std::sqrt(a.u))};}
inline I nth(I x,int n){
    need(x.l>=0&&n>0);
    if(x.u<1e-180){ need(n<=10); return I(0,1e-17); }
    double a=std::pow(x.l,1./n),b=std::pow(x.u,1./n);
    need(a>=0&&b>=0);
    if(x.l<1e-180)a=0;
    int it=0;
    while(a>0&&powi(a,n).u>x.l){need(++it<512);a=dn(a);}
    while(x.u>0&&powi(b,n).l<x.u){need(++it<1024);b=up(b);}
    return {a,b};
}
inline I pi(){return {0x1.921fb54442d18p+1,0x1.921fb54442d19p+1};}
#endif
inline void check_env(){
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8 && FLT_EVAL_METHOD==0);
    need(std::fegetround()==FE_TONEAREST);
    volatile double sub=std::numeric_limits<double>::denorm_min();
    need(sub>0&&sub+sub>sub&&sub/2==0);
    need(up(-1)==-0x1.fffffffffffffp-1&&dn(1)==0x1.fffffffffffffp-1&&up(0)>0);
}
// S(r) is the repulsion lost in replacing the points by balls of radius a.
inline I rS(I r,I a){
    I t=r/a;
    return powi(positive(2-t),4)*(sq(t)+8*t+10)/160;
}
inline I ballvol(I r){return (4*pi()/3)*cube(r);}
struct XC {
    int n;
    I A,B,a,lambda,k,scale,f;
    XC(int n,double A,double B,double a,double lambda,double k)
        :n(n),A(A),B(B),a(a),lambda(lambda),k(k) {
        need(n>=2 && A>0&& B>0&&a>0&&k>0&&lambda>=1&&lambda<=1.5);
        scale=sq(nth(lambda,3));f=(5-2*this->lambda)*scale/3;
    }
    I slope(I t)const{return (4*A+5*B*t)*t/3;}
};
