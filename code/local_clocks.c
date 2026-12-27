// Chain with one clock per bond. The clocks have independent uniform random angles. In every period each bond makes one contact, in the order in which the clocks strike.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 S[4]; static inline u64 rl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static inline u64 rnd(void){u64 r=rl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rl(S[3],45);return r;}
static inline double U(void){return ((rnd()>>11)+0.5)*0x1p-53;}
static inline double Ex(void){return -log(U());}
static int N,cov;static double b;static u64 al[16]; // cov=1: m_c=2c^2+2c+1, for N=3 the three arcs
static void init(u64 seed){for(int i=0;i<4;i++){seed+=0x9E3779B97F4A7C15ull;u64 z=seed;z=(z^(z>>30))*0xBF58476D1CE4E5B9ull;z=(z^(z>>27))*0x94D049BB133111EBull;S[i]=z^(z>>31);}
  for(int c=0;c<N;c++){double a=cov?c*(c+1)/(2.0*N):c*(c+1)/(double)N;a-=floor(a);al[c]=(u64)(a*0x1p64);}}
static inline double meet(u64*px,double*ex,u64*py,double*ey){u64 r=*px-*py;u128 w=(u128)r*N+(N==2?(rnd()&1):rnd()%N);unsigned c=(unsigned)(w>>64);u64 r1=(u64)w;double s=*ex+*ey,q=*ex;
  *ex=(*ex+c*s)/N;*ey=s-*ex;u64 y=*py-(u64)c*r+al[c];if(b!=0){double t=b*s;t-=floor(t);y-=(u64)(t*0x1p64);}*py=y;*px=y+r1;return q-*ex;}
static double*key;static int cmp(const void*a,const void*c){double x=key[*(int*)a],y=key[*(int*)c];return x<y?-1:x>y;}
int main(int n,char**v){int mode=atoi(v[2]);int L=atoi(v[3]);long T=atol(v[4]),R=atol(v[5]);N=atoi(v[6]);b=atof(v[7]);cov=n>9?atoi(v[9]):0;init(atoll(v[1]));
  double sg=(N-1.)/(2.*N),lam=sg/(2*(1-sg));u64*p=malloc(8*(L+2));double*e=malloc(8*(L+2)),*g=malloc(8*(L+2));key=malloc(8*(L+2));int*o=malloc(4*(L+2));
  if(mode==1){double q=0,qq=0,hm=0,ex=0;for(long r=0;r<R;r++){for(int x=0;x<L;x++){p[x]=rnd();e[x]=Ex();key[x]=U();o[x]=x;}qsort(o,L,4,cmp);double h=0;for(int x=0;x<L;x++)h+=key[x]>key[(x+1)%L]?.5:-.5;hm+=fabs(h);
      double Q=0;for(long k=0;k<T;k++)for(int i=0;i<L;i++){int x=o[i],y=x+1==L?0:x+1;Q+=meet(p+x,e+x,p+y,e+y);}Q=Q*Q/(4.*T*L);q+=Q;qq+=Q*Q;
      double W=0;for(int x=0;x<L;x++)g[x]=0;for(long k=0;k<T;k++)for(int i=0;i<L;i++){int x=o[i],y=x+1==L?0:x+1;double c=g[x],h=g[y];W+=2*sg*(c-h)+2*sg;g[x]=(1-sg)*c+sg*h-sg;g[y]=(1-sg)*h+sg*c+sg;}ex+=W/(4.*T*L);} // exact mean for these clocks
    q/=R;qq/=R;printf("GK local clocks L=%d N=%d b=%g, %ld periods: %.4f+-%.4f exact %.4f, limit lambda=%.4f, mean |h*|=%.1f\n",L,N,b,T,q,sqrt((qq-q*q)/R),ex/R,lam,hm/R);}
  if(mode==3){double A=.5,s=2.*T/L/L,f=exp(-4*M_PI*M_PI*lam*s),m1=0,m2=0,w=0,q2=0,nb=0,ex=0,*h0=malloc(8*L);int srt=n>8?atoi(v[8]):0;for(long r=0;r<R;r++){for(int x=0;x<L;x++){p[x]=rnd();g[x]=Ex();e[x]=(1+A*cos(2*M_PI*x/L))*g[x];key[x]=srt?(x+U())/L:U();o[x]=x;}qsort(o,L,4,cmp);
      for(long k=0;k<T;k++)for(int i=0;i<L;i++){int x=o[i],y=x+1==L?0:x+1;double gx=g[x],gy=g[y],ex=e[x],sv=e[x]+e[y];meet(p+x,e+x,p+y,e+y);double c=sv>0?rint((N*e[x]-ex)/sv):0;g[x]=(gx+c*(gx+gy))/N;g[y]=gx+gy-g[x];}
      for(int x=0;x<L;x++)h0[x]=1+A*cos(2*M_PI*x/L);for(long k=0;k<T;k++)for(int i=0;i<L;i++){int x=o[i],y=x+1==L?0:x+1;double h=h0[x],u=h0[y];h0[x]=(1-sg)*h+sg*u;h0[y]=(1-sg)*u+sg*h;}
      for(int x=0;x<L;x++)ex+=h0[x]*cos(2*M_PI*x/L)*2/L; // exact mean for these clocks
      double a=0;for(int x=0;x<L;x++){double Tl=1+A*f*cos(2*M_PI*x/L),h=e[x]/Tl;a+=e[x]*cos(2*M_PI*x/L);w+=(e[x]-Tl*g[x])*(e[x]-Tl*g[x]);q2+=h*h/2;nb+=h*e[(x+1)%L]/(1+A*f*cos(2*M_PI*((x+1)%L)/L));}a*=2./L;m1+=a;m2+=a*a;}
    m1/=R;m2/=R;double z=(double)R*L;printf("LE local clocks%s L=%d N=%d b=%g %ld periods: amplitude %.4f+-%.4f exact %.4f heat equation %.4f | E h^2/2 %.4f neighbours %.4f | L*E(e-T g)^2 %.3f\n",srt?" (sorted)":"",L,N,b,T,m1,sqrt((m2-m1*m1)/R),ex/R,A*f,q2/z,nb/z,L*w/z);}
  if(mode==4){double Tp=1.5,Tm=.5,q=0,qq=0;long W=T/3;double q0=0;for(long r=0;r<R;r++){for(int x=0;x<=L+1;x++){p[x]=rnd();e[x]=Ex();}for(int x=0;x<=L;x++){key[x]=U();o[x]=x;}qsort(o,L+1,4,cmp);double Q=0,Q0=0;
      for(long k=0;k<T;k++)for(int i=0;i<=L;i++){int x=o[i];if(x==0){double c=e[1];p[1]=rnd();e[1]=Tp*Ex();if(k>=W)Q0+=e[1]-c;}else if(x==L){p[L]=rnd();e[L]=Tm*Ex();}else{double t=meet(p+x,e+x,p+x+1,e+x+1);if(k>=W)Q+=t;}}
      Q/=(L-1.)*(T-W);q+=Q;qq+=Q*Q;q0+=Q0/(T-W);}q/=R;qq/=R;printf("NESS local clocks%s L=%d N=%d b=%g: energy per period %.5f+-%.5f (at the left end %.5f) exact %.5f\n",cov?" (three arcs)":"",L,N,b,q,sqrt((qq-q*q)/R),q0/R,(N-1.)*(Tp-Tm)/((N+1.)*L-2));}
}
