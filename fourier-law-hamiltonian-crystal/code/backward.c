// The crystal backwards in time (d=1, one clock, b=0). The inverse of a contact is c=floor(N e_x/s), e_x -> N e_x - c s, e_y -> s - (new e_x), s=e_x+e_y.
// The energies move by themselves, and the digits come from the division of the energy instead of the phases. The start is the local Gibbs state with the profile 1+A cos(2 pi x/L).
// The energies are real numbers with infinitely many random digits. Digits beyond the double precision are drawn when they are needed.
// usage: backward seed L turns samples N A
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
static u64 S[4]; static inline u64 rl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static inline u64 rnd(void){u64 r=rl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rl(S[3],45);return r;}
static inline double U(void){return ((rnd()>>11)+0.5)*0x1p-53;}
int main(int n,char**v){u64 seed=atoll(v[1]);for(int i=0;i<4;i++){seed+=0x9E3779B97F4A7C15ull;u64 z=seed;z=(z^(z>>30))*0xBF58476D1CE4E5B9ull;z=(z^(z>>27))*0x94D049BB133111EBull;S[i]=z^(z>>31);}
  int L=atoi(v[2]);long T=atol(v[3]),R=atol(v[4]);int N=atoi(v[5]);double A=atof(v[6]),D=(N-1.)/(2.*(N+1)),*e=malloc(8*L),m1=0,m2=0;
  for(long r=0;r<R;r++){for(int x=0;x<L;x++)e[x]=-(1+A*cos(2*M_PI*x/L))*log(U());
    for(long k=2*T-1;k>=0;k--)for(int x=k%2;x<L;x+=2){int y=x+1==L?0:x+1;double s=e[x]+e[y],w=N*(e[x]/s)+(U()-.5)*N*0x1p-51;if(w<0)w=0;int c=(int)w;if(c>N-1)c=N-1;e[x]=s*(w-c);if(e[x]>s)e[x]=s;e[y]=s-e[x];}
    double a=0;for(int x=0;x<L;x++)a+=e[x]*cos(2*M_PI*x/L)*2/L;m1+=a;m2+=a*a;}
  m1/=R;m2/=R;printf("backwards in time L=%d N=%d %ld turns, start %.2f: amplitude %.4f+-%.4f, heat equation %.4f\n",L,N,T,A,m1,sqrt((m2-m1*m1)/R),A*exp(-4*M_PI*M_PI*D*2.*T/L/L));}
