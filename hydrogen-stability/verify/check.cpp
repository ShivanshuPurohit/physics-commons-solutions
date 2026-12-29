#include "exchange.hpp"
#include "rays.hpp"
#include "trials.hpp"
#include <string>

static double best[15][15];
static const char* source[15][15];

// Emit a second, coarser certificate for the independent integer accounting
// in Assembly.lean. The conversion back to a ratio must enclose the price.
int micro(double price){
    need(0<=price&&price<10);
    int m=int(price*1000000)+1;
    need(price<=(I(m)/1000000).l);
    return m;
}

void certificate(Row r){
    Trial t(("profiles/"+std::string(r.file)+".txt").c_str());
    std::printf("Trial %s  n <= %d  p <= %d\n",r.file,t.n,t.p);
    Rays s(t,r.steps);
    Search check(s.z,t.M,r.grid,r.tol);
    need(check.run());
    double loss=pair_loss(s.z,t.M,s.y[0].k,I(t.kg)*t.theta,s.excess);
    auto [finite,inf]=s.run(r.steps);
    int cap=14;
    while(cap>1&&(I(t.K)*t.M).l<.5*(cap-1))cap--;
    need(cap>=3);
    // A lower bound per electron for the Coulomb energy of the smeared
    // fluctuations, from the angular Fourier variance and a Yukawa kernel.
    I a=s.z.a, x=a*root(I(2)*(cap-1)/3);
    I variance=I(9)/(8*cube(a)*(cap-1))*positive(1-I(3)/(2*x));
    I electron=I(t.mu)+I(3)/(5*a)+r.tol-variance;
    std::printf("pair %.10g  electron %.10g  grid %.10g  variance %.10g\n",loss,electron.u,(check.nerr*t.n).u,variance.l);
    std::printf("  [ %d, %d, %d, %d, %d, %d, %d, %d ], -- %s\n",
        t.n,t.p,cap,micro(finite),micro(inf),micro(electron.u),micro((check.nerr*t.n).u),micro(loss),r.file);
    for(int n=2;n<=t.n;n++)for(int p=n==2?1:2;p<=t.p&&p+n<=14;p++){
        if(n+p>cap)continue;
        int same=(n/2)*((n-1)/2);
        I cost=(I(inf)+I(finite)*(p-1)+electron*n+check.nerr*t.n+I(loss)*same)/(n+p-1);
        if(!source[n][p]||cost.u<best[n][p]){
            best[n][p]=cost.u;source[n][p]=r.file;
        }
    }
}
int main(int argc,char**argv){
    check_env();std::setbuf(stdout,nullptr);
    need(argc==1||argc==2);
    if(argc==2&&std::string(argv[1])=="--negative-control"){
        Search false_claim(XC(3,.390,.284,3.61,1.496,2.27),.95,.002,.004);
        need(false_claim.witness());
        std::puts("FALSE CLAIM REJECTED");
        return 0;
    }
    kinetic_inputs();
    check_shoot();
    one_electron();
    check_D();
    for(auto row:rows)if(argc==1||row.file==std::string(argv[1]))certificate(row);
    int count=0;
    double worst=0;
    for(int N=3;N<=14;N++)for(int n=2;n<=max(2,N-2);n++){
        int p=N-n;
        if(!source[n][p]&&argc==2)continue;
        need(source[n][p]!=nullptr);
        worst=max(worst,best[n][p]);count++;
        std::printf("(%2d,%2d) %-4s %.10f\n",n,p,source[n][p],best[n][p]);
    }
    std::printf("%d sectors  maximum %.10g\n",count,worst);
    need(count>0);
    if(argc==1){
        need(count==67&&worst<(I(247)/500).l);
        std::puts("VERIFIED finite-sector inequalities");
    }
}
