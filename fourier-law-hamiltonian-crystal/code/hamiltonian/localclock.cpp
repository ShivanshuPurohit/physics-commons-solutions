// Integrates Hamilton's equations of (Hloc),(window): L atoms, L clocks, all dynamical.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include <string>
#include "dual.hpp"
using namespace std; double BZ; const double PI=acos(-1.0); typedef vector<double> V; typedef Du<7> D7;
int L,N; double b,om=1.7,tau=1.3,Om; vector<int> m;
template<class T> T Vn(int nn,T px,T py,T Jx,T Jy){ T r=dfrac(px-py); T f=dfrac((double)nn*r); T s=Jx+Jy; return dmin(Jx*Jy/s, s*(f*(1.0-f))); }
int md(int x){return ((x%L)+L)%L;}
double fr(double x){return x-floor(x);}
double ell(const V&y,int x){double t=y[2*L+x];return 0.5*fr((t-y[2*L+md(x-1)])/(2*PI))*fr((t-y[2*L+md(x+1)])/(2*PI));}
double zeta(const V&y,int x){return fr(y[2*L+x]/(2*PI))/ell(y,x);}
D7 bond(D7 px,D7 py,D7 Jx,D7 Jy,D7 tm,D7 t0,D7 tp){
  D7 l=0.5*(dfrac((1/(2*PI))*(t0-tm))*dfrac((1/(2*PI))*(t0-tp))); D7 ze=dfrac((1/(2*PI))*t0)/l; if(ze.v<=0||ze.v>=1)return D7(0.0);
  D7 g1=3.0*bump(3.0*ze),g2=3.0*bump((-1.0)+3.0*ze),g3=3.0*bump((-2.0)+3.0*ze);
  D7 r=dfrac(px-py);int c=(int)floor(N*r.v);if(c>=N)c=N-1; D7 s=Jx+Jy;
  return (D7(-Om/(2*PI))/l)*( (2*PI/N*m[c])*(g1*Vn<D7>(N,px,py,Jx,Jy)) + (6*PI)*(g2*Vn<D7>(1,px,py,Jx,Jy)) + (PI*b)*(g3*(s*s)) );
}
D7 bondv(const V&y,int x){int z=md(x+1);return bond(D7::var(y[x],0),D7::var(y[z],1),D7::var(y[L+x],2),D7::var(y[L+z],3),D7::var(y[2*L+md(x-1)],4),D7::var(y[2*L+x],5),D7::var(y[2*L+md(x+1)],6));}
double Hval(const V&y){double h=0;for(int x=0;x<L;x++)h+=Om*y[3*L+x]+om*y[L+x]+bondv(y,x).v;return h;}
void rhs(const V&y,V&f){ V dp(L,0.0),dJ(L,om),dt(L,0.0);
  for(int x=0;x<L;x++){D7 h=bondv(y,x);int z=md(x+1);dp[x]+=h.g[0];dp[z]+=h.g[1];dJ[x]+=h.g[2];dJ[z]+=h.g[3];dt[md(x-1)]+=h.g[4];dt[x]+=h.g[5];dt[md(x+1)]+=h.g[6];}
  for(int i=0;i<L;i++){f[i]=dJ[i]/(2*PI);f[L+i]=-dp[i]/(2*PI);f[2*L+i]=Om;f[3*L+i]=-dt[i];} }
// U_y as in the paper: Omega * sum over bonds x in {y-1,y,y+1} of  E_pair-part * g(zeta) dzeta/dtheta_y
double Uy(const V&y,int w){ double u=0; for(int j=-1;j<=1;j++){int x=md(w+j); int z=md(x+1);
    D7 tm=D7::var(y[2*L+md(x-1)],4),t0=D7::var(y[2*L+x],5),tp=D7::var(y[2*L+md(x+1)],6);
    D7 l=0.5*(dfrac((1/(2*PI))*(t0-tm))*dfrac((1/(2*PI))*(t0-tp))); D7 ze=dfrac((1/(2*PI))*t0)/l; if(ze.v<=0||ze.v>=1)continue;
    double dz= md(x-1)==w?ze.g[4]:(x==w?ze.g[5]:ze.g[6]);
    D7 zz(ze.v); double g1=3*bump(3.0*zz).v,g2=3*bump((-1.0)+3.0*zz).v,g3=3*bump((-2.0)+3.0*zz).v;
    double r=fr(y[x]-y[z]);int c=min(N-1,(int)floor(N*r));double s=y[L+x]+y[L+z];
    double VN=Vn<D7>(N,D7(y[x]),D7(y[z]),D7(y[L+x]),D7(y[L+z])).v,V1=Vn<D7>(1,D7(y[x]),D7(y[z]),D7(y[L+x]),D7(y[L+z])).v;
    u+=Om*dz*(2*PI/N*m[c]*g1*VN+6*PI*g2*V1+PI*b*g3*s*s);} return u;}
long overlaps=0,steps=0; double minU=1e9,maxUdev=0,maxHdev=0,maxHsum=0,minIabs=1e9,maxU=0; double H0; V E0;
void inspect(const V&y){ steps++; vector<int> on(L); for(int x=0;x<L;x++){double z=zeta(y,x);on[x]=(z>1e-12&&z<1-1e-12);} for(int x=0;x<L;x++)if(on[x]&&on[md(x+1)])overlaps++;
  double tot=0; for(int w=0;w<L;w++){double acc=Om*y[3*L+w]-E0[w]; double u=Uy(y,w); minU=min(minU,u); maxU=max(maxU,u); minIabs=min(minIabs,y[3*L+w]); maxUdev=max(maxUdev,fabs(acc-u)/(1+fabs(u))); tot+=E0[w]+om*y[L+w];}
  double H=Hval(y); maxHdev=max(maxHdev,fabs(H-H0)/(1+maxU)); maxHsum=max(maxHsum,fabs(H0-tot)); }
void integrate(V&y,double T,double tol){
  static const double a[7][6]={{0},{1./5},{3./40,9./40},{44./45,-56./15,32./9},{19372./6561,-25360./2187,64448./6561,-212./729},{9017./3168,-355./33,46732./5247,49./176,-5103./18656},{35./384,0,500./1113,125./192,-2187./6784,11./84}};
  static const double e[7]={71./57600,0,-71./16695,71./1920,-17253./339200,22./525,-1./40};
  int M=y.size(); vector<V> k(7,V(M)); V u(M); double t=0,h=1e-2*T; rhs(y,k[0]);
  auto cap=[&](const V&y,const V&f){double c=1e9;for(int x=0;x<L;x++){double z=zeta(y,x);if(z>1.0)continue;c=min(c,0.01*2*tau*ell(y,x));int w=md(x+1);double vr=fabs(f[x]-f[w]),s=y[L+x]+y[L+w],vu=fabs(f[L+x])/s,u=y[L+x]/s,r=fr(y[x]-y[w]);
      for(int q=0;q<2;q++){int nn=q?1:N;double zz=fr(nn*r),di=min(zz,1-zz);if(vr>0)c=min(c,0.2*max(di,1e-9)/(nn*vr));} if(vu>0)c=min(c,0.2*max(min(u,1-u),1e-9)/vu);}return c;};
  double hmin=1e-13*max(T,1e-6);
  while(t<T*(1-1e-14)){ h=min(h,max(cap(y,k[0]),hmin)); if(t+h>T)h=T-t;
    for(int s=1;s<7;s++){u=y;for(int j=0;j<s;j++)if(a[s][j]!=0)for(int i=0;i<M;i++)u[i]+=h*a[s][j]*k[j][i];rhs(u,k[s]);}
    double er=0;for(int i=0;i<3*L;i++){double z=0;for(int s=0;s<7;s++)z+=e[s]*k[s][i];er=max(er,fabs(h*z));}
    for(int i=3*L;i<M;i++){double z=0;for(int s=0;s<7;s++)z+=e[s]*k[s][i];er=max(er,1e-2*fabs(h*z)/(1+fabs(y[i])));} er/=tol;
    if(er<=1||h<=hmin){t+=h;y=u;k[0]=k[6];inspect(y);}
    h*=min(3.0,max(0.15,0.9*pow(er+1e-30,-0.2))); if(h<hmin)h=hmin; } }
double wrap(double x){x-=floor(x+0.5);return fabs(x);}
int main(int ac,char**av){ // L N b seed mode gap m0 m1 ...   mode 0: random angles; 1: neighbours differ by gap (monotone); 2: zigzag with gap
  BZ=bumpnorm();L=atoi(av[1]);N=atoi(av[2]);b=atof(av[3]);int seed=atoi(av[4]),mode=atoi(av[5]);double gap=atof(av[6]);for(int c=0;c<N;c++)m.push_back(atoi(av[7+c]));Om=PI/tau;
  mt19937_64 g(seed);uniform_real_distribution<double>U(0,1);V y(4*L); double nu=0.3;
  for(int i=0;i<L;i++){y[i]=U(g);y[L+i]=-log(1-U(g));}
  for(int tr=0;;tr++){ double sh=U(g); for(int i=0;i<L;i++)y[2*L+i]=2*PI*(mode==0?U(g):fr(sh+(mode==1?i*gap:(i%2)*gap+(i/2)*gap*0.01))); bool ok=true; for(int i=0;i<L;i++)if(zeta(y,i)<=1.0000001)ok=false; if(ok)break; if(tr>200000){puts("no start");return 1;} }
  E0.resize(L); for(int i=0;i<L;i++){E0[i]=0.01+nu*U(g); y[3*L+i]=E0[i]/Om;} H0=Hval(y);
  for(int i=0;i<L;i++)y[2*L+i]-=2*PI; double minl=1;for(int i=0;i<L;i++)minl=min(minl,ell(y,i));
  // event list: begins and ends of all contacts in one period
  struct Ev{double t;int x;int type;}; vector<Ev> ev; double per=2*tau; int per_n=1;
  for(int x=0;x<L;x++)for(int n=0;n<per_n;n++){double ts=(-y[2*L+x]/(2*PI)+n)*per;ev.push_back({ts,x,0});ev.push_back({ts+per*ell(y,x),x,1});}
  sort(ev.begin(),ev.end(),[](const Ev&a,const Ev&b){return a.t<b.t;});
  double t=0,ep=0,eJ=0,ret=0;int nc=0;V beg(5*L); int conc=0,maxconc=0;
  for(auto&E:ev){ if(E.t>t){integrate(y,E.t-t,1e-12);t=E.t;} int x=E.x,z=md(x+1);
    if(E.type==0){beg[5*x]=y[x];beg[5*x+1]=y[z];beg[5*x+2]=y[L+x];beg[5*x+3]=y[L+z];beg[5*x+4]=t;conc++;maxconc=max(conc,maxconc);}
    else{ conc--; nc++; double p0=beg[5*x],p1=beg[5*x+1],J0=beg[5*x+2],J1=beg[5*x+3],dt=t-beg[5*x+4],s=J0+J1,r=fr(p0-p1);int c=(int)floor(N*r);
      double Jn=(J0+c*s)/N,q1=p1-c*r+((2*c+1)*(2*c+1)-m[c])/(4.0*N)-b*s,q0=q1+N*r,ro=om*dt/(2*PI);
      ep=max(ep,max(wrap(y[x]-ro-q0),wrap(y[z]-ro-q1)));eJ=max(eJ,max(fabs(y[L+x]-Jn),fabs(y[L+z]-(s-Jn)))); } }
  double I_err=0; bool idle=true; for(int x=0;x<L;x++)if(zeta(y,x)<1&&zeta(y,x)>0)idle=false;
  for(int w=0;w<L;w++)I_err=max(I_err,fabs(Om*y[3*L+w]-E0[w]-Uy(y,w))); string ms;for(int c:m)ms+=to_string(c)+",";
  printf("L=%d N=%d m=%-10s b=%.2f mode=%d gap=%-6g min ell=%.1e | contacts=%d (max %d at once) rule err: phase %.1e J %.1e | adjacent overlaps=%ld | min U_y=%.1e max U_y=%.1e, |Omega I-E-U|/(1+U)<%.1e, min I=%.4f | |H-H0|/(1+Umax)<%.1e, |H-sumE-sum e|<%.1e\n",L,N,ms.c_str(),b,mode,gap,minl,nc,maxconc,ep,eJ,overlaps,minU,maxU,maxUdev,minIabs,maxHdev,maxHsum);
}
