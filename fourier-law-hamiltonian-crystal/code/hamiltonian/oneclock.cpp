// Integrates Hamilton's equations of the paper's H (eq. (H)) for the whole crystal,
// form 2 pi sum dphi^dJ + dtheta^dI, and compares every slot with the contact rule.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include <string>
#include "dual.hpp"
using namespace std; double BZ; const double PI=acos(-1.0); typedef vector<double> V;
int d,L,N,n; double b,om=1.7,tau=1.3,Om; vector<int> m; vector<vector<pair<int,int>>> P;
typedef Du<5> D5;
template<class T> T Vn(int nn,T px,T py,T Jx,T Jy){ T r=dfrac(px-py); T f=dfrac((double)nn*r); T s=Jx+Jy; return dmin(Jx*Jy/s, s*(f*(1.0-f))); }
D5 pairH(int k,D5 px,D5 py,D5 Jx,D5 Jy,D5 th){           // the bracket of (H) with its minus sign
  D5 z(0.0);
  // position inside the k-th of 2d arcs
  D5 w=((double)(2*d)/(2*PI))*th; double wv=w.v-(2*d)*floor(w.v/(2*d)); D5 q=w; q.v=wv-(k-1);
  if(q.v<=0||q.v>=1) return z;
  D5 g1=(3/tau)*bump(3.0*q), g2=(3/tau)*bump((-1.0)+3.0*q), g3=(3/tau)*bump((-2.0)+3.0*q);
  D5 r=dfrac(px-py); int c=(int)floor(N*r.v); if(c>=N)c=N-1;
  D5 s=Jx+Jy;
  return (-1.0)*( (2*PI/N*m[c])*(g1*Vn<D5>(N,px,py,Jx,Jy)) + (6*PI)*(g2*Vn<D5>(1,px,py,Jx,Jy)) + (PI*b)*(g3*(s*s)) );
}
double Hval(const V&y){ double h=Om*y[2*n+1]; for(int i=0;i<n;i++)h+=om*y[n+i];
  for(int k=1;k<=2*d;k++)for(auto&p:P[k-1]) h+=pairH(k,y[p.first],y[p.second],y[n+p.first],y[n+p.second],y[2*n]).v; return h;}
long nrhs=0;
void rhs(const V&y,V&f){ nrhs++; V dp(n,0.0),dJ(n,om); double dth=0;
  for(int k=1;k<=2*d;k++)for(auto&p:P[k-1]){int x=p.first,z=p.second;
    D5 h=pairH(k,D5::var(y[x],0),D5::var(y[z],1),D5::var(y[n+x],2),D5::var(y[n+z],3),D5::var(y[2*n],4));
    dp[x]+=h.g[0];dp[z]+=h.g[1];dJ[x]+=h.g[2];dJ[z]+=h.g[3];dth+=h.g[4];}
  for(int i=0;i<n;i++){f[i]=dJ[i]/(2*PI); f[n+i]=-dp[i]/(2*PI);} f[2*n]=Om; f[2*n+1]=-dth; }
double minI,maxHerr,H0;
void integrate(V&y,double T,double tol){        // Dormand-Prince 5(4), step control catches the kinks
  static const double a[7][6]={{0},{1./5},{3./40,9./40},{44./45,-56./15,32./9},{19372./6561,-25360./2187,64448./6561,-212./729},{9017./3168,-355./33,46732./5247,49./176,-5103./18656},{35./384,0,500./1113,125./192,-2187./6784,11./84}};
  static const double e[7]={71./57600,0,-71./16695,71./1920,-17253./339200,22./525,-1./40};
  auto hcap=[&](const V&y,const V&f){ double c=1e9; for(auto&S:P)for(auto&p:S){int x=p.first,w=p.second;double vr=fabs(f[x]-f[w]),vu=fabs(f[n+x]);
      double r=y[x]-y[w];r-=floor(r);double s=y[n+x]+y[n+w],u=y[n+x]/s; vu/=s; for(int q=0;q<2;q++){int nn=q?1:N;double z=nn*r;z-=floor(z);double di=min(z,1-z);if(vr>0)c=min(c,0.2*max(di,1e-9)/(nn*vr));}
      if(vu>0)c=min(c,0.2*max(min(u,1-u),1e-9)/vu);} return c;};
  int M=y.size(); vector<V> k(7,V(M)); V u(M); double t=0,h=1e-3; rhs(y,k[0]);
  while(t<T-1e-15*T){ h=min(h,max(hcap(y,k[0]),1e-13)); if(t+h>T)h=T-t;
    for(int s=1;s<7;s++){ u=y; for(int j=0;j<s;j++)if(a[s][j]!=0)for(int i=0;i<M;i++)u[i]+=h*a[s][j]*k[j][i]; rhs(u,k[s]); }
    double er=0; for(int i=0;i<M;i++){double z=0;for(int s=0;s<7;s++)z+=e[s]*k[s][i]; er=max(er,fabs(h*z));} er/=tol;
    if(er<=1||h<1e-13){ t+=h; y=u; k[0]=k[6]; minI=min(minI,y[2*n+1]); }
    h*=min(3.0,max(0.15,0.9*pow(er+1e-30,-0.2))); if(h<1e-13)h=1e-13; } }
double wrap(double x){x-=floor(x+0.5);return fabs(x);}
int main(int ac,char**av){ // d L N b seed m0 m1 ...
  BZ=bumpnorm(); d=atoi(av[1]);L=atoi(av[2]);N=atoi(av[3]);b=atof(av[4]);int seed=atoi(av[5]);for(int c=0;c<N;c++)m.push_back(atoi(av[6+c]));
  Om=PI/(d*tau); n=1;for(int i=0;i<d;i++)n*=L; P.resize(2*d);
  vector<int> stride(d,1);for(int i=1;i<d;i++)stride[i]=stride[i-1]*L;
  for(int i=0;i<d;i++)for(int x=0;x<n;x++){int xi=(x/stride[i])%L;int y=x+(((xi+1)%L)-xi)*stride[i];P[2*i+(xi%2)].push_back({x,y});}
  for(auto&p:P){vector<int> cnt(n,0);for(auto&q:p){cnt[q.first]++;cnt[q.second]++;}for(int x:cnt)if(x!=1){printf("not a perfect matching\n");return 1;}}
  mt19937_64 g(seed);uniform_real_distribution<double>U(0,1);V y(2*n+2);
  for(int i=0;i<n;i++){y[i]=U(g);y[n+i]=-log(1-U(g));} y[2*n]=0; double Ec=0.05; y[2*n+1]=Ec/Om;
  H0=Hval(y);minI=1e9; double maxphase=0,maxJ=0,maxE=0,maxHd=0,maxIret=0,maxOne=0; V z0=y;V pred=y; int kmax=4*d; double maxEc=0;
  for(int k=0;k<kmax;k++){ V y0=y; integrate(y,tau,1e-12);
    // prediction of the contact rule from the state at the beginning of this slot, common rotation om*tau/2pi
    V q=y0; for(auto&p:P[k%(2*d)]){int x=p.first,w=p.second;double r=y0[x]-y0[w];r-=floor(r);int c=(int)floor(N*r);double s=y0[n+x]+y0[n+w];
      double Jx=(y0[n+x]+c*s)/N, al=((2*c+1)*(2*c+1)-m[c])/(4.0*N); q[n+x]=Jx;q[n+w]=s-Jx;q[w]=y0[w]-c*r+al-b*s;q[x]=q[w]+N*r;}
    for(int i=0;i<n;i++){ maxphase=max(maxphase,wrap(y[i]-om*tau/(2*PI)-q[i])); maxJ=max(maxJ,fabs(y[n+i]-q[n+i])); }
    double H=Hval(y),E=0;for(int i=0;i<n;i++)E+=om*y[n+i];double E0=0;for(int i=0;i<n;i++)E0+=om*z0[n+i];
    maxE=max(maxE,fabs(E-E0));maxHd=max(maxHd,fabs(H-H0));maxEc=max(maxEc,fabs(H-E-Ec));maxIret=max(maxIret,fabs(Om*y[2*n+1]-Ec));
  }
  string ms;for(int c:m)ms+=to_string(c)+",";
  printf("d=%d L=%d N=%d m=%-14s b=%.2f slots=%d | rule: phase err %.1e, J err %.1e | drift: sum e %.1e, H %.1e, E_c %.1e | clock energy back within %.1e, min Omega*I=%.4f (E_c=%.2f) rhs=%ld\n",d,L,N,ms.c_str(),b,kmax,maxphase,maxJ,maxE,maxHd,maxEc,maxIret,Om*minI,Ec,nrhs);
}
