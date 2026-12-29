// Crystal of oscillators. Contact of (x,y): r=phi_x-phi_y in [0,1), c=floor(N r), s=e_x+e_y,
//   e_x'=(e_x+c s)/N, e_y'=s-e_x', phi_y'=phi_y-c r+alpha_c-b s, phi_x'=phi_y'+N r.
// Phases are 64-bit integers (units 2^-64); the digits beyond the 64th are drawn when needed (random real initial phases).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 S[4]; static inline u64 rl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static inline u64 rnd(void){u64 r=rl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rl(S[3],45);return r;}
static inline double U(void){return ((rnd()>>11)+0.5)*0x1p-53;}
static inline double Ex(void){return -log(U());}
static int N; static double b; static u64 al[16];
static void init(u64 seed,int cov){for(int i=0;i<4;i++){seed+=0x9E3779B97F4A7C15ull;u64 z=seed;z=(z^(z>>30))*0xBF58476D1CE4E5B9ull;z=(z^(z>>27))*0x94D049BB133111EBull;S[i]=z^(z>>31);}
  for(int c=0;c<N;c++){double a=cov?c*(c+1)/(2.0*N):c*(c+1)/(double)N;a-=floor(a);al[c]=(u64)(a*0x1p64);}}
static inline double meet(u64*px,double*ex,u64*py,double*ey){ // returns energy passing from x to y
  u64 r=*px-*py;u128 w=(u128)r*N+(N==2?(rnd()&1):rnd()%N);unsigned c=(unsigned)(w>>64);u64 r1=(u64)w;double s=*ex+*ey,q=*ex;
  *ex=(*ex+c*s)/N;*ey=s-*ex;u64 y=*py-(u64)c*r+al[c];if(b!=0){double t=b*s;t-=floor(t);y-=(u64)(t*0x1p64);}*py=y;*px=y+r1;return q-*ex;}
int main(int n,char**v){
  int mode=atoi(v[2]);int d=atoi(v[3]),L=atoi(v[4]);long T=atol(v[5]),R=atol(v[6]);N=atoi(v[7]);b=atof(v[8]);int cov=atoi(v[9]);init(atoll(v[1]),cov);
  double sg=(N-1.)/(2.*N),lam=sg/(2*(1-sg)),D=lam/d;long V=1;for(int i=0;i<d;i++)V*=L;
  u64*p=malloc(8*V);double*e=malloc(8*V),*g=malloc(8*V);long st[4];st[0]=1;for(int i=1;i<=d;i++)st[i]=st[i-1]*L;
  #define CO(x,i) (((x)/st[i])%L)
  #define UP(x,i) ((x)+(CO(x,i)==L-1?-(L-1)*st[i]:st[i]))
  if(mode==1){ // one-sided correlation of the total current, and the mean square over T turns, in equilibrium at k_BT=1
    int Mm=6;double*co=calloc(d*d*(2*d*Mm+1),8),ms=0,ms2=0;int W=2*d*Mm+1;long K=T*2*d;double*Q=malloc(8*d*K);long cnt=0;
    for(long rp=0;rp<R;rp++){for(long x=0;x<V;x++){p[x]=rnd();e[x]=Ex();}for(long k=0;k<K;k++){int i=(k%(2*d))/2,par=k%2;for(int c=0;c<d;c++)Q[k*d+c]=0;
        for(long x=0;x<V;x++)if(CO(x,i)%2==par){long y=UP(x,i);Q[k*d+i]+=meet(p+x,e+x,p+y,e+y);}}
      for(int c=0;c<d;c++){double s=0;for(long k=0;k<K;k++)s+=Q[k*d+c];s=s*s/(2.*K*V);ms+=s;ms2+=s*s;}
      for(long k=0;k+W<=K;k++)for(int m=0;m<W;m++)for(int a=0;a<d;a++)for(int c=0;c<d;c++)co[(m*d+a)*d+c]+=Q[k*d+a]*Q[(k+m)*d+c];cnt+=K-W+1;}
    long nn=R*d;ms/=nn;ms2/=nn;double s0=sg*T*2;for(int m=1;m<2*T;m++)s0+=2*(2*T-m)*sg*sg*pow(2*sg-1,m-1);
    printf("GK d=%d L=%d N=%d b=%g: mean square of current over %ld turns %.4f+-%.4f exact %.4f, limit D=%.4f\n",d,L,N,b,T,ms,sqrt((ms2-ms*ms)/nn),s0/(2.*K),D);
    if(d==1){printf("   correlations by slot distance:");for(int m=0;m<7;m++)printf(" %.4f(%.4f)",co[m]/cnt/V,m?sg*sg*pow(2*sg-1,m-1):sg);printf("\n");}
    else{printf("   one-sided tensor:");for(int a=0;a<d;a++)for(int c=0;c<d;c++){double s=0;for(int m=0;m<W;m++)s+=(m?1:.5)*co[(m*d+a)*d+c];printf(" %.4f",s/cnt/V);}printf("\n");}
  } else if(mode==3){ // local equilibrium and heat equation, profile 1+A cos(2 pi x_1/L)
    double A=.5;long K=T*2*d;double s=(double)K/L/L,f=exp(-4*M_PI*M_PI*D*s);double m1=0,m2=0,w=0,q2=0,nb=0,q1=0;double*tau=malloc(8*V);
    for(long x=0;x<V;x++)tau[x]=1+A*cos(2*M_PI*CO(x,0)/L);
    for(long rp=0;rp<R;rp++){u64*pp=p;for(long x=0;x<V;x++){pp[x]=rnd();g[x]=Ex();e[x]=tau[x]*g[x];}
      for(long k=0;k<K;k++){int i=(k%(2*d))/2,par=k%2;for(long x=0;x<V;x++)if(CO(x,i)%2==par){long y=UP(x,i);u64 r=p[x]-p[y];(void)r;double gx=g[x],gy=g[y],ex=e[x],sv=e[x]+e[y];
          meet(p+x,e+x,p+y,e+y);double c=sv>0?rint((N*e[x]-ex)/sv):0;g[x]=(gx+c*(gx+gy))/N;g[y]=gx+gy-g[x];}}
      double a=0;for(long x=0;x<V;x++){double Tl=1+A*f*cos(2*M_PI*CO(x,0)/L),h=e[x]/Tl;a+=e[x]*cos(2*M_PI*CO(x,0)/L);w+=(e[x]-Tl*g[x])*(e[x]-Tl*g[x]);q1+=h;q2+=h*h/2;nb+=h*e[UP(x,0)]/(1+A*f*cos(2*M_PI*CO(UP(x,0),0)/L));}
      a*=2./V;m1+=a;m2+=a*a;}
    double ex=0;for(long k=0;k<K;k++){int i=(k%(2*d))/2,par=k%2;for(long x=0;x<V;x++)if(CO(x,i)%2==par){long y=UP(x,i);double h=tau[x],u=tau[y];tau[x]=(1-sg)*h+sg*u;tau[y]=(1-sg)*u+sg*h;}}
    for(long x=0;x<V;x++)ex+=tau[x]*cos(2*M_PI*CO(x,0)/L)*2/V; // exact mean for this L
    m1/=R;m2/=R;double z=(double)R*V;printf("LE d=%d L=%d N=%d b=%g slots %ld: amplitude %.4f+-%.4f exact %.4f heat equation %.4f | E h %.4f E h^2/2 %.4f neighbours %.4f | L*E(e-T G)^2 = %.3f\n",d,L,N,b,K,m1,sqrt((m2-m1*m1)/R),ex,A*f,q1/z,q2/z,nb/z,L*w/z);
  } else if(mode==4){ // chain of L atoms between exchange chains; T+=1.5,T-=0.5; phases and energies of the outer atoms from the initial state only
    long tot=2*T+4,Z=L+2*tot;p=malloc(8*Z);e=malloc(8*Z);double Tp=atof(v[10]),Tm=atof(v[11]);long warm=T/3;double*pr=calloc(L,8);double q=0,qq=0;
    for(long rp=0;rp<R;rp++){for(long i=0;i<Z;i++){long x=i-tot+1;p[i]=rnd();e[i]=Ex()*(x<=0?Tp:x>L?Tm:1.);}double Q=0;
      for(long k=0;k<2*T;k++){int par=k%2;long rch=2*T-k+2;long lo=-rch,hi=L+rch;for(long x=lo;x<hi;x++)if(((x%2)+2)%2==par){long i=x+tot-1;if(i<0||i+1>=Z)continue;
            if(x>=1&&x<L){double t=meet(p+i,e+i,p+i+1,e+i+1);if(k>=2*warm)Q+=t;}else{u64 a=p[i];p[i]=p[i+1];p[i+1]=a;double c=e[i];e[i]=e[i+1];e[i+1]=c;}}
        if(k>=2*warm)for(int x=1;x<=L;x++)pr[x-1]+=e[x+tot-1];}
      Q/=(L-1.)*(T-warm);q+=Q;qq+=Q*Q;}
    q/=R;qq/=R;printf("NESS L=%d N=%d b=%g T=%g,%g: energy per turn %.5f+-%.5f exact %.5f | profile",L,N,b,Tp,Tm,q,sqrt((qq-q*q)/R),(N-1.)*(Tp-Tm)/((N+1.)*L-2));
    for(int x=0;x<L;x+=(L>10?L/5:1)){double ln=Tp+(Tm-Tp)*(x+lam)/(L-1+2*lam);printf(" %.3f(%.3f)",pr[x]/R/(2*(T-warm)),ln);}printf("\n");
  }
}
