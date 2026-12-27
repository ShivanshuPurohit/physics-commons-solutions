// forward-mode dual numbers, K partial derivatives
#pragma once
#include <cmath>
template<int K> struct Du{ double v; double g[K];
  Du(double a=0):v(a){for(int i=0;i<K;i++)g[i]=0;}
  static Du var(double a,int k){Du r(a); r.g[k]=1; return r;} };
template<int K> Du<K> operator+(Du<K> a,const Du<K>&b){a.v+=b.v;for(int i=0;i<K;i++)a.g[i]+=b.g[i];return a;}
template<int K> Du<K> operator-(Du<K> a,const Du<K>&b){a.v-=b.v;for(int i=0;i<K;i++)a.g[i]-=b.g[i];return a;}
template<int K> Du<K> operator*(const Du<K>&a,const Du<K>&b){Du<K> r(a.v*b.v);for(int i=0;i<K;i++)r.g[i]=a.g[i]*b.v+a.v*b.g[i];return r;}
template<int K> Du<K> operator/(const Du<K>&a,const Du<K>&b){Du<K> r(a.v/b.v);for(int i=0;i<K;i++)r.g[i]=(a.g[i]-r.v*b.g[i])/b.v;return r;}
template<int K> Du<K> operator*(double c,Du<K> a){a.v*=c;for(int i=0;i<K;i++)a.g[i]*=c;return a;}
template<int K> Du<K> operator+(double c,Du<K> a){a.v+=c;return a;}
template<int K> Du<K> operator-(double c,Du<K> a){a.v=c-a.v;for(int i=0;i<K;i++)a.g[i]=-a.g[i];return a;}
template<int K> Du<K> dexp(const Du<K>&a){Du<K> r(std::exp(a.v));for(int i=0;i<K;i++)r.g[i]=r.v*a.g[i];return r;}
template<int K> Du<K> dfrac(Du<K> a){a.v-=std::floor(a.v);return a;}   // fractional part, slope one
inline double dfloor(double x){return std::floor(x);}
template<int K> Du<K> dmin(const Du<K>&a,const Du<K>&b){return a.v<b.v?a:b;}
extern double BZ;                                   // normalisation of the bump
template<int K> Du<K> bump(const Du<K>&t){          // smooth, support [0,1], integral 1
  if(t.v<=1e-3||t.v>=1-1e-3) return Du<K>(0.0);     // e^{-1000}: identically zero in double precision
  return (1.0/BZ)*dexp(Du<K>(-1.0)/(t*(1.0-t))); }
inline double bumpnorm(){ long double s=0; int n=20000; for(int i=1;i<n;i++){long double t=(long double)i/n; s+=expl(-1/(t*(1-t)));} return (double)(s/n);}
