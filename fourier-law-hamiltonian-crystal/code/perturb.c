// Is normal conduction tied to the exact tuning? Pulses with time integrals 1+d1 and 1+d2: the points run along the squares a little too far or too short.
// d=1 ring, N=2, equilibrium: spread of energy from the current, mean square of the time-integrated current over T turns.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t S[4]; static inline uint64_t rl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(void){uint64_t r=rl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rl(S[3],45);return r;}
static inline double U(void){return ((rnd()>>11)+0.5)*0x1p-53;}
static inline double run(double*X,double*Y,double turns){ // clockwise along the square; returns integral of (Y+1/2)dX
  double mu=fmax(fabs(*X),fabs(*Y)),left=turns*2*mu,I=0;if(mu==0)return 0;
  while(left>0){double st;if(*Y>=mu&&*X<mu){st=fmin(left,mu-*X);I+=(*Y+.5)*st;*X+=st;if(st<left)*X=mu;}
    else if(*X>=mu&&*Y>-mu){st=fmin(left,*Y+mu);*Y-=st;if(st<left)*Y=-mu;}
    else if(*Y<=-mu&&*X>-mu){st=fmin(left,*X+mu);I-=(*Y+.5)*st;*X-=st;if(st<left)*X=-mu;}
    else{st=fmin(left,mu-*Y);*Y+=st;if(st<left)*Y=mu;}left-=st;}
  return I;}
int main(int n,char**v){uint64_t seed=atoll(v[1]);for(int i=0;i<4;i++){seed+=0x9E3779B97F4A7C15ull;uint64_t z=seed;z=(z^(z>>30))*0xBF58476D1CE4E5B9ull;z=(z^(z>>27))*0x94D049BB133111EBull;S[i]=z^(z>>31);}
  int L=atoi(v[2]);long T=atol(v[3]),R=atol(v[4]);double d1=atof(v[5]),d2=atof(v[6]);double*p=malloc(8*L),*J=malloc(8*L);int nc=6;double ms[8]={0},m2[8]={0};
  for(long rp=0;rp<R;rp++){for(int x=0;x<L;x++){p[x]=U();J[x]=-log(U());}double Q=0;int ic=0;
    for(long k=0;k<2*T;k++){for(int x=k%2;x<L;x+=2){int y=(x+1)%L;double s=J[x]+J[y],u=J[x]/s,r=p[x]-p[y];r-=floor(r);int c=(int)(2*r);if(c>1)c=1;double X=2*r-c-.5,Y=u-.5,mu=fmax(fabs(X),fabs(Y)),dp;
        dp=-.5*(.25-mu*mu)*(1+d1);dp-=run(&X,&Y,1+d1)/2;double r1=(X+.5+c)/2;X=r1-.5;mu=fmax(fabs(X),fabs(Y));dp-=3*(.25-mu*mu)*(1+d2);dp-=run(&X,&Y,3*(1+d2));
        double nx=(Y+.5)*s;Q+=J[x]-nx;J[x]=nx;J[y]=s-nx;p[y]+=dp;p[y]-=floor(p[y]);p[x]=p[y]+X+.5;p[x]-=floor(p[x]);}
      if((k+1)%(2*T/nc)==0&&ic<nc){double z=Q*Q/(2.*(k+1)*L);ms[ic]+=z;m2[ic]+=z*z;ic++;}}}
  printf("d1=%+.2f d2=%+.2f L=%d: D from current over n slots:",d1,d2,L);for(int i=0;i<nc;i++){double a=ms[i]/R;printf(" %ld:%.4f(%.0f)",(i+1)*(2*T/nc),a,1e4*sqrt((m2[i]/R-a*a)/R));}printf("\n");}
