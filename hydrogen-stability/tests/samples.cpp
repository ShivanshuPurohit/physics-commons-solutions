#include "../verify/exchange.hpp"
#include "../verify/rays.hpp"
#include "../verify/trials.hpp"
#include <random>
#include <string>
int main(){
 std::mt19937 gen(2387746);
 int nbox=0,ndiff=0;
 for(const auto& item:rows){
    std::string id=item.file;
    Trial t(("verify/profiles/"+id+".txt").c_str());
    XC c(t.n,t.A,t.B,t.a,t.lambda,t.k0);
    Search X(c,t.M,item.grid,item.tol);
    int D=X.N,levels=X.t.size();
    auto emit=[&](int i,int j,int k){
        Entry v=X.at(i,j,k);
        printf("%s %d %d %d %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n",id.c_str(),i,j,k,X.r[i],X.r[i+1],X.r[j],X.r[j+1],X.t[k],v.q.l,v.q.u,v.h.l,v.h.u);
    };
    for(int i:{0,1,2,D/3,D/2,2*D/3,D-2,D-1})
     for(int j:{0,i/2,max(0,i-1),i})for(int k:{0,1,210,350,640,levels-1})emit(i,j,k);
    for(int h=0;h<250;h++){
      int i=gen()%D,j=gen()%D;
      emit(max(i,j),min(i,j),gen()%levels);
    }
    for(int h=0;h<75;h++){
      Box b{vector<int>(D),vector<int>(D),I(0,50)};
      vector<I> v(D);
      I total=0;
      double radius=.3+.001*(gen()%4410);
      double power=.6+.01*(gen()%430);
      double cutoff=radius*(1.1+.001*(gen()%1440));
      for(int j=0;j<D;j++){
        double x=.5*(X.r[j]+X.r[j+1]);
        v[j]= x>cutoff ? 0. : 1./(1+std::pow(x/radius,power));
        total=total+v[j]*X.m[j];
      }
      vector<int> l(D),u(D);
      I value=0;
      for(int i=0;i<D&&v[i].l>0;i++){
        v[i]=v[i]*t.n/total;
        auto w=nth(v[i],3);
        l[i]=max(0,X.idx(w.l)-1);u[i]=X.idx(w.u);
        need(X.z[l[i]].u<=v[i].l&&X.z[u[i]].l>=v[i].u);
        int k=1+gen()%(h%4==0?60:5);
        b.l[i]=max(0,l[i]-k);b.u[i]=min(levels-1,u[i]+k);
      }
      need(X.order(b));
      for(int i=0;i<D&&u[i];i++){
        I q=0;
        for(int j=0;j<D&&u[j];j++)
           q=q+X.m[j]*v[j]*X.at(i,j,u[j]).q.range();
        I w=X.t[u[i]];
        value=value+X.m[i]*v[i]*(q/2-(c.A+c.B*w)*w);
      }
      int split;need((value/t.n).l<=X.score(b,split));nbox++;
      for(int trial=0;trial<100;trial++){
        int i=gen()%D,j=gen()%D,s=gen()%levels,k=gen()%levels,med=gen()%D;
        I direct=0;
        for(int d=0;d<D&&u[d];d++){
          auto a=X.at(i,d,u[d]);auto m=X.at(j,d,l[d]);
          direct=direct+X.m[d]*v[d]*(a.q.range()+X.at(i,d,s).h.range()-m.q.range()-X.at(j,d,k).h.range());
        }
        need((direct/2).l<=X.diff(b,i,s,j,k,med));ndiff++;
        need((direct/2).l<=X.diff(b,i,s,j,k,0));ndiff++;
      }
    }
    fprintf(stderr,"cumulative score checks %d, potential difference checks %d\n",nbox,ndiff);
 }
}
