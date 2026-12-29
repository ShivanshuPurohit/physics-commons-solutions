#pragma once
#include "shells.hpp"
#include <chrono>
// Branches enclose t = cube root of density on each shell.
// Bounds are indices in Grid::t, never rounded inwards.
using Vec=vector<double>;
struct Box { vector<int> l,u; I mu; };
struct Search:Table {
    XC c;
    double eps;
    vector<I> z,F,masscut;
    long nodes=0,leaves=0;
    int depth=0;
    double largest=-1e9;
    std::chrono::steady_clock::time_point begin=std::chrono::steady_clock::now();
    Search(XC c,I M,double e,double eps):Table(c,M,e,eps),c(c),eps(eps){
        I sum=0;
        for(double v:t){z.push_back(cube(I(v)));F.push_back(c.slope(v));}
        z[0]=F[0]=0;
        for(I w:m){sum=sum+w;masscut.push_back(sum);}
        // F'(z_max) <= 3/2 (4pi/3)^(1/3) n^(2/3) t_max
        need((I(3)/2*nth(4*pi()*sq(c.n)/3,3)*t.back()).u<F.back().l);
    }
    int idx(double x)const{
        auto j=std::lower_bound(t.begin(),t.end(),x)-t.begin();
        return min(int(t.size())-1,int(j));
    }
    int above(double target,int b)const{
        while(b>0&&F[b-1].l>target)b--;
        return b;
    }
    int below(double target,int a)const{
        while(a+1<int(t.size())&&F[a+1].u<target)a++;
        return a;
    }
    bool order(Box& b)const{
        for(int i=N-2;i>=0;i--)b.l[i]=max(b.l[i],b.l[i+1]);
        for(int i=1;i<N;i++)b.u[i]=min(b.u[i],b.u[i-1]);
        I L=0,U=0;
        for(int i=0;i<N;i++){
            if(b.l[i]>b.u[i])return false;
            L=L+m[i]*z[b.l[i]];U=U+m[i]*z[b.u[i]];
        }
        return b.mu.l<=b.mu.u && L.l<=c.n && U.u>=c.n;
    }
    bool mass(Box& b)const{
        I tail=0,head=0;
        for(int i=N-1;i>=0;i--){
            while(b.u[i]>0&&(tail+z[b.u[i]-1]*masscut[i]).l>c.n)b.u[i]--;
            tail=tail+z[b.l[i]]*m[i];
        }
        for(int i=0;i<N;i++){
            I v=masscut.back()-(i?masscut[i-1]:I(0));
            while(b.l[i]+1<int(t.size())&&(head+z[b.l[i]+1]*v).u<c.n)b.l[i]++;
            head=head+z[b.u[i]]*m[i];
        }
        if(!order(b))return false;
        I prev=0;
        Vec drop(N);
        for(int i=0;i+1<N;i++){
            if(prev.u>c.n)prev=I(c.n);
            I z0=z[b.u[i]]*m[i],z1=z[b.u[i+1]]*m[i+1];
            drop[i]=(prev*(inv[i]-inv[i+1])+z0*(diag[i]-inv[i+1])+z1*(inv[i+1]-diag[i+1])).u;
            prev=prev+z0;
            b.l[i+1]=below((F[b.l[i]]-drop[i]).l,b.l[i+1]);
        }
        for(int i=N-2;i>=0;i--)b.u[i]=above((F[b.u[i+1]]+drop[i]).u,b.u[i]);
        return order(b);
    }
    // Upper bound for U_i(s) - U_j(t). A negative index denotes zero.
    double diff(const Box& b,int i,int s,int j,int t0,int median)const{
        auto entry=[&](int a,int d,int k){return a<0?Entry{Cell(I(0)),Cell(I(0))}:at(a,d,k);};
        int v=(b.l[median]+b.u[median])/2;
        double shift=.5*((entry(i,median,v).h.l+entry(i,median,s).h.l)-
                         (entry(j,median,v).h.l+entry(j,median,t0).h.l));
        I sum=2*I(shift)*c.n;
        for(int d=0;d<N&&b.u[d];d++){
            int l=b.l[d],u=b.u[d];
            auto il=entry(i,d,l), iu=entry(i,d,u), jl=entry(j,d,l),ju=entry(j,d,u);
            I h=entry(i,d,s).h.range()-entry(j,d,t0).h.range()-2*I(shift);
            I left=z[l]*(il.q.range()-jl.q.range()+h);
            I right=z[u]*(iu.q.range()-ju.q.range()+h);
            // Both tangent bounds below hold on the full density interval.
            I dl=il.h.range()-ju.h.range()+h, du=iu.h.range()-jl.h.range()+h;
            I dz=z[u]-z[l];
            double y=min((left+positive(dl)*dz).u,(right+positive(-du)*dz).u);
            if(l!=u && dl.u>0 && du.l<0){
                I qd=z[u]*iu.q.range()-z[l]*il.q.range();
                I e0=qd-dz*iu.h.range(),e1=dz*il.h.range()-qd;
                double alpha=std::clamp((left.u+e0.u-right.u)/max(1.e-30,e0.u+e1.u),0.,1.);
                y=min(y,max((left+(1-I(alpha))*e0).u,(right+I(alpha)*e1).u));
            }
            sum=sum+I(y)*m[d];
        }
        return (sum/2).u;
    }
    bool shrink(Box& b,int rounds)const{
        for(int it=0;it<rounds;it++){
            if(!mass(b))return false;
            Vec width(N),cum(N);
            double tot=0,wm=0;
            for(int j=0;j<N;j++){
                width[j]=m[j].mid()*(z[b.u[j]].u-z[b.l[j]].l);
                wm+=width[j];tot+=m[j].mid()*(z[b.u[j]].u+z[b.l[j]].l)*.5;
                cum[j]=tot;
            }
            int med=0;while(med<N-1&&wm>2*width[med])wm-=2*width[med++];
            vector<int> anchor{-1};
            for(double target:{.2,.57,.86}){
                int best=-1;double score=1e9;
                for(int j=0;j<N&&b.l[j];j++){
                    double r=F[b.u[j]].u-F[b.l[j]].l;
                    double val=r*r+.035*std::abs(cum[j]/tot-target);
                    if(val<score){score=val;best=j;}
                }
                if(best>=0&&std::find(anchor.begin(),anchor.end(),best)==anchor.end())anchor.push_back(best);
            }
            Box w=b;
            I mandatory=0;
            for(int i=0;i<N;i++)mandatory=mandatory+m[i]*z[b.l[i]]*t[b.l[i]];
            w.mu.l=max(w.mu.l,((5*I(eps)+c.A*mandatory/c.n)/3).l);
            for(int i=0;i<N&&b.u[i];i++){
                int l=b.l[i],u=b.u[i],mid=(l+u)/2;
                double lo=-diff(b,-1,0,i,u,med),hi=diff(b,i,l,-1,0,med);
                w.mu.l=max(w.mu.l,(I(lo)-F[u]).l);
                if(l)w.mu.u=min(w.mu.u,(I(hi)-F[l]).u);
                if(w.mu.l>w.mu.u)return false;
                double lb=(I(lo)-w.mu).l,ub=(I(hi)-w.mu).u;
                if(lb>F[u].u || (l&&ub<F[l].l))return false;
                w.l[i]=below(lb,l);w.u[i]=above(ub,u);
                // Test at the midpoint and use that U decreases with test t.
                for(int j:anchor){
                    if(j==i)continue;
                    int aj=j<0?0:b.u[j],bj=j<0?0:b.l[j];
                    I y=j<0?-w.mu:I(F[bj].l,F[aj].u);
                    double upper=(y+diff(b,i,mid,j,aj,med)).u;
                    double lower=(y-diff(b,j,bj,i,mid,med)).l;
                    w.u[i]=min(w.u[i],max(mid,above(upper,u)));
                    w.l[i]=max(w.l[i],min(mid,below(lower,l)));
                    if(w.u[i]<=mid&&w.l[i]<mid){
                        ub=(y+diff(b,i,l,j,aj,med)).u;
                        if(l&&ub<F[l].l)return false;
                        w.u[i]=above(ub,w.u[i]);
                    }
                    if(w.l[i]>=mid&&w.u[i]>mid){
                        lb=(y-diff(b,j,bj,i,u,med)).l;
                        if(lb>F[u].u)return false;
                        w.l[i]=below(lb,w.l[i]);
                    }
                }
            }
            if(!order(w))return false;
            bool end=b.l==w.l&&b.u==w.u;
            b=std::move(w);
            if(end)break;
        }
        return true;
    }
    // These are auxiliary choices. The score inequality works with any
    // reference in the box, any positive weights, shifts and multiplier.
    vector<int> reference(const Box& b,int D)const{
        vector<int> ref(D);
        Vec x(D),g(D);
        for(int i=0;i<D;i++)x[i]=.5*(z[b.l[i]].l+z[b.u[i]].u);
        for(int it=0;it<=5;it++){
            for(int i=0;i<D;i++)ref[i]=std::clamp(idx(std::cbrt(x[i])),b.l[i],b.u[i]);
            if(it==5)break;
            std::fill(g.begin(),g.end(),0.);
            for(int i=0;i<D;i++)for(int j=0;j<D;j++)
                g[i]+=.5*m[j].mid()*x[j]*(at(i,j,ref[j]).q.l+at(i,j,ref[i]).h.l);
            double low=0,hi=2,aa=.4*c.A.l/c.B.l;
            Vec v(D);
            for(int k=0;k<18;k++){
                double mu=.5*(low+hi),s=0;
                for(int i=0;i<D;i++){
                    double u=std::sqrt(aa*aa+max(0.,g[i]-mu)*.6/c.B.l)-aa;
                    v[i]=std::clamp(u*u*u,z[b.l[i]].mid(),z[b.u[i]].mid());
                    s+=v[i]*m[i].mid();
                }
                if(s>c.n)low=mu;else hi=mu;
            }
            for(int i=0;i<D;i++)x[i]=.4*x[i]+.6*v[i];
        }
        return ref;
    }
    // Upper bound for max_{0<=d<=w} a*d+b*d*d
    static double quad(double a,double b,double w){
        if(b<0&&a<=0)return 0;
        if(b<0 && (I(a)+2*I(b)*w).l<=0)return (sq(positive(I(a)))/(-4*I(b))).u;
        return max(0.,((I(a)+I(b)*w)*w).u);
    }
    double score(const Box& b,int& split)const{
        int D=N;while(D>1&&!b.u[D-1])D--;
        auto ref=reference(b,D);
        Vec a(D),x(D),y(D),wt(D),H(D*D),wc(D);
        vector<I> G(D);
        I base=0,dm=c.n;
        double tot=0;
        for(int i=0;i<D;i++){
            int v=ref[i];
            x[i]=(z[v]-z[b.l[i]]).u;y[i]=(z[b.u[i]]-z[v]).u;
            wt[i]=max(max(x[i],y[i]),1e-20);
            tot+=wt[i]*m[i].mid();
            dm=dm-m[i]*z[v];
            I t0=t[v],s=t[b.u[i]];
            // minimum curvature of the Bregman quotient on this interval
            wc[i]=((c.A*(sq(s)+(2*s+t0)*t0/3)+c.B*(cube(s)+2*sq(s)*t0+(4*s+2*t0)*sq(t0)/3))/sq(sq(s)+s*t0+sq(t0))).l;
        }
        int pivot=0;while(pivot<D-1&&tot>2*wt[pivot]*m[pivot].mid()){
            tot-=2*wt[pivot]*m[pivot].mid();pivot++;
        }
        for(int i=0;i<D;i++){
            a[i]=.5*(at(i,pivot,ref[i]).h.l+at(i,pivot,ref[pivot]).h.l)-.5*at(pivot,pivot,ref[pivot]).h.l;
        }
        for(int i=0;i<D;i++){
            I q=0,h=0;
            for(int j=0;j<D;j++){
                Entry f=at(i,j,ref[j]);I g=at(i,j,ref[i]).h.range();
                q=q+m[j]*z[ref[j]]*f.q.range();h=h+m[j]*z[ref[j]]*g;
                H[i*D+j]=mag((g+f.h.range())*.5-a[i]-a[j]);
            }
            I u=t[ref[i]];
            base=base+m[i]*z[ref[i]]*(.5*q-u*(c.A+c.B*u));
            G[i]=(q+h)*.5-F[ref[i]]+dm*a[i];
        }
        double best=1e100;
        for(int rep=0;rep<3;rep++){
            Vec k(D),d(D);
            for(int i=0;i<D;i++){
                I h=0;
                for(int j=0;j<D;j++)h=h+H[i*D+j]*m[j]*wt[j];
                k[i]=(.5*h/wt[i]-wc[i]).u;
            }
            double lo=-.5,hi=1,mu=0;
            for(int it=0;it<18;it++){
                mu=.5*(lo+hi);
                double sum=0;
                for(int i=0;i<D;i++){
                    double h=G[i].mid()-mu;
                    d[i]=k[i]<0?std::clamp(-.5*h/k[i],-x[i],y[i]):(h+k[i]*(y[i]-x[i])>0?y[i]:-x[i]);
                    sum+=d[i]*m[i].mid();
                }
                if(sum>dm.mid())lo=mu;else hi=mu;
            }
            I upper=base+mu*dm;
            double maxgain=-1;int pick=-1;
            for(int i=0;i<D;i++){
                I g=G[i]-mu;
                double val=max(quad(g.u,k[i],y[i]),quad(-g.l,k[i],x[i]));
                upper=upper+val*m[i];
                wt[i]=.4*wt[i]+.6*std::abs(d[i]);
                double v=(val+.0001)*m[i].mid()*(x[i]+y[i])*std::pow(r[i+1],.5);
                if(v>maxgain&&b.u[i]-b.l[i]>=2){maxgain=v;pick=i;}
            }
            if(upper.u<best){split=pick;best=upper.u;}
            if((upper/c.n).u<=eps)break;
        }
        return (I(best)/c.n).u;
    }
    bool branch(Box b,int d=0){
        nodes++;depth=max(depth,d);
        if(nodes%500==0) std::fprintf(stderr,"%ld nodes depth %d elapsed %.1fs t0 [%.4g,%.4g]\n",nodes,d,
            std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count(),t[b.l[0]],t[b.u[0]]);
        if(!shrink(b,7))return true;
        int split=-1;double bound=score(b,split);
        if(bound<=eps){leaves++;largest=max(largest,bound);return true;}
        if(split<0||d>=150||nodes>200000){
            std::fprintf(stderr,"unresolved %.8g at depth %d mu [%.5g,%.5g]\n",bound,d,b.mu.l,b.mu.u);
            for(int i=0;i<N&&b.u[i];i+=5)std::fprintf(stderr,"%.4g: %.4g-%.4g\n",r[i],t[b.l[i]],t[b.u[i]]);
            return false;
        }
        int k=(b.l[split]+b.u[split])/2;
        Box other=b;
        b.u[split]=k;other.l[split]=k;
        bool more= (t[k]*r[split+1] < .55);
        if(more)std::swap(b,other);
        return (!order(b)||branch(b,d+1))&&(!order(other)||branch(other,d+1));
    }
    // Regression check of both the mass shift and the nonlinear envelope.
    // This test density has mass exactly n, including the normalization.
    bool witness()const{
        Box b{vector<int>(N),vector<int>(N),I(0)};
        vector<I> v(N);I den=0;
        for(int i=0;i<N;i++){
            double r0=(r[i]+r[i+1])/2;
            v[i]=std::pow(max(0.,1-r0*r0/7.4),6);
            den=den+m[i]*v[i];
        }
        for(int i=0;i<N;i++)if(v[i].u>0){
            v[i]=v[i]*c.n/den;
            I w=nth(v[i],3);
            b.u[i]=idx(w.u);b.l[i]=max(0,idx(w.l)-1);
            need(z[b.l[i]].u<=v[i].l&&z[b.u[i]].l>=v[i].u);
        }
        I value=0;
        for(int i=0;i<N&&b.u[i];i++){
            I q=0,h=0;
            for(int j=0;j<N&&b.u[j];j++){
                q=q+m[j]*v[j]*at(i,j,b.u[j]).q.range();
                h=h+m[j]*v[j]*at(i,j,b.u[i]).h.range();
            }
            need(((q+h)/2).l<=diff(b,i,b.u[i],-1,0,N/2));
            I u=t[b.u[i]];
            value=value+m[i]*v[i]*(q/2-(c.A+c.B*u)*u);
        }
        if((value/c.n).l>eps){
            std::fprintf(stderr,"lower witness J/n >= %.9f exceeds %.9f\n",(value/c.n).l,eps);
            return true;
        }
        return false;
    }
    bool run(){
        if(witness())return false;
        Box box{vector<int>(N,0),vector<int>(N,int(t.size()-1)),I((5*I(eps)/3).l,F.back().u+2)};
        // mu is bounded by the potential at the largest density.
        box.mu.u=(I(3)/2*nth(4*pi()*sq(c.n)/3,3)*t.back()).u;
        bool ok=branch(box);
        std::printf("n=%d success=%d branches=%ld score leaves=%ld depth=%d max=%.8g error <= %.9g\n",c.n,ok,nodes,leaves,depth,largest,(eps+nerr).u);
        return ok;
    }
};
