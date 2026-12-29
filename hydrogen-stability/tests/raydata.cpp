#include "../verify/exchange.hpp"
#include "../verify/rays.hpp"
#include "../verify/trials.hpp"
#include <set>
#include <string>
int main(){
 for(const auto& item:rows){
   const char *id=item.file;
   int d=item.steps;
   Trial t(("verify/profiles/"+std::string(id)+".txt").c_str());
   Rays a(t,d),b=a;
   int n=a.N;
   std::printf("%s %d\n",id,n);
   for(int i=0;i<=n;i++)std::printf("%.17g ",a.y[i].r.mid());
   std::puts("");
   std::set<int> targets;
   for(double r:{.01,.013,.097,.155,.268,.32,.35,.36,.375,.386,.387,.388,.389,.39,.391,.4,.45,.519,.52,.521,.65,.80,.94,1.,1.14,1.6,1.81,2.,2.51,3.8,4.79}){
      int j=d;
      while(j+1<n&&a.y[j].r.mid()<r)j++;
      targets.insert(j);targets.insert(j+1);
   }
   for(int j=d;j<n;j+=10){targets.insert(j);targets.insert(j+1);}
   targets.insert(n);
   std::printf("%zu\n",targets.size());
   for(int i=n;i>=d;i--){
     auto w=a.flux(i);double edge=0;double cost=b.ray(i,edge);
     if(!targets.count(i))continue;
     std::printf("%d %.17g %.17g",i,cost,edge);
     for(double x:w)std::printf(" %.17g",x);
     std::puts("");
   }
 }
}
