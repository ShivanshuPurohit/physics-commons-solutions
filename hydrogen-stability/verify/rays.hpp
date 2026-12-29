#pragma once
#include "costs.hpp"
#include "kinetic.hpp"
#include <fstream>
// 8 localization values at the listed hundredths, followed by 120 values
// of r*v spaced by .04, with r*v=1 at zero. All read doubles are exact
// dyadic trial coefficients. Each height function is linearly interpolated.
struct Trial {
    int n,p;
    double A,B,a,lambda,k0,K,M,mu,theta,kg,kl;
    std::array<int,8> knots{0,13,26,39,52,65,80,100};
    std::array<double,8> h;
    std::array<double,121> g;
    explicit Trial(const char* file){
        std::ifstream in(file);
        in>>n>>p>>A>>B>>a>>lambda>>k0>>K>>M>>mu>>theta;
        g[0]=1;
        for(double& y:h)in>>y;
        for(int i=1;i<=120;i++)in>>g[i];
        need(in.good()&&p>=2&&n>=2&&K==(n==2?K2:KT)&&theta>0&&theta<1&&mu>0);
        need(M>0&&M<=3&&n<=12&&p<=12);
        for(int i=0;i<8;i++)need(h[i]>0&&h[i]<=1&&(i==0||h[i-1]<=h[i]));
        kg=n==3?KG:K; kl=n==3?KL:K;
        need(h.back()==1&&(I(kg)*theta).l>=k0);
    }
    std::pair<I,I> values(int j,int d) const {
        int k=0;while(k<6 && knots[k+1]*d<=j)k++;
        I s=I(j-knots[k]*d)/((knots[k+1]-knots[k])*d);
        I y=j>=100*d?I(1):I(h[k])+s*(I(h[k+1])-h[k]);
        int i=min(119,j/(4*d));
        I x=I(g[i])+I(j-i*4*d)/(4*d)*(I(g[i+1])-g[i]);
        return {y,x};
    }
};

struct Node{ I r,h,g,k,c,loss,e; };
struct Segment{ I len,dg,dh,cc,left,right,field; };

struct Rays {
    XC z;
    Trial t;
    vector<Node> y;
    vector<Segment> cell;
    I excess=0,fixed;
    Vec weight,off,diag,m,c,v,sol;
    int N;
    Rays(Trial data,int d):z(data.n,data.A,data.B,data.a,data.lambda,data.k0),t(data){
        need(d>0&&d<=500);
        I C=I(1545)/10000*z.lambda*nth(z.a*cube(t.M),5);
        I D=0;
        fixed=0;
        int j=0;
        for(;;){
            auto [h,g]=t.values(j,d);
            I r=I(j)/(100*d),k=I(t.kg)*t.theta*cube(h)*nth(h,3);
            I loss=C*logplus(z.k/k);
            I e=positive(I(1)/fivefourths(k)-I(1)/fivefourths(I(t.kg)*t.theta));
            y.push_back({r,h,g,k,k*t.kl/t.kg*z.f-z.B,loss,e});
            if(j==480*d)break;
            int step=j>=200*d?4:(j>=100*d?2:1);
            j+=min(step,(4*d-j%(4*d)));
        }
        N=int(y.size())-1;
        m.resize(N);diag.resize(N);off.resize(N);weight.resize(N);c.resize(N);v.resize(N);sol.resize(N+1);
        for(int i=0;i<N;i++){
            auto [r,h,g,k,c0,loss,e]=y[i]; auto [b,H,G,K,c1,L,E]=y[i+1];
            I len=b-r,dg=(G-g)/len,dh=(H-h)/len,P=g-r*dg;
            // chord error for k*f = const h^(10/3)
            I cc=(I(70)/72)*t.theta*t.kl*z.f*sq(H-h)*H*nth(H,3);
            need((c0-cc).l>0);
            I vol=ballvol(b)-ballvol(r);
            excess=excess+t.p*vol*sq(e);
            I right=4*pi()*len*(sq(r)/2+2*r*len/3+sq(len)/4);
            I fee=0;
            if(i>0){
                I inv=len/r/b;
                D=D+sq(1-P)*inv/2;
                fee=sq(P)*inv/2;
            } else need(t.g[0]==1);
            cell.push_back({len,dg,dh,cc,vol-right,right,fee});
            // untrusted data for finding fluxes
            double a=r.mid(),u=b.mid(),len0=len.mid();
            double hc=(h.mid()+H.mid())*.5;
            weight[i]=4*pi().mid()*u*u/(len0+(i+1<N?(y[i+2].r.mid()-u):len0));
            m[i]=vol.mid();
            c[i]=(c0.mid()+c1.mid())*.5;
            v[i]=(a*(2*g.mid()+G.mid())+u*(g.mid()+2*G.mid()))/(2*(a*a+a*u+u*u))
                 -t.mu+(loss.mid()+L.mid())*.5;
            diag[i]=hc;
            sol[i]=std::exp(-1.35*a);
        }
        // On the exterior, constant r*v and h=1. Zero flux suffices.
        I R=y[N].r,Y=y[N].g;
        need((positive(Y)/R+sq(z.A)/(4*y[N].c)+y[N].loss).u<=t.mu);
        fixed=fixed+D+sq(1-Y)/(2*R);
        I tail=sq(Y)/(2*R);
        for(int i=N-1;i>=0;i--){
            I tmp=cell[i].field;
            cell[i].field=tail;
            tail=tail+tmp;
        }
    }
    // Heuristic only. A failed guess can increase the bound, never lower it.
    Vec flux(int n){
        Vec d(n),l(n),u(n),a(n+1);
        a[0]=1;
        for(int i=0;i<n;i++){
            double g=diag[i];
            d[i]=((i?weight[i-1]:0)+(i+1<n?weight[i]:0))*(1-t.theta*g*g)-m[i]*v[i];
            if(i)off[i]=-weight[i-1]*(1-t.theta*g*diag[i-1]);
        }
        double damping=0;
        for(int it=0;it<55;it++){
            bool ok=true;
            for(int i=0;i<n;i++){
                double w=std::cbrt(sol[i]*sol[i]);
                double g=-t.A*t.A/(4*c[i]),s=damping;
                if(2*w*c[i]>t.A){
                    g=(5*c[i]*w-4*t.A)*w/3;
                    s+=(10*c[i]*w-4*t.A)*w*2/9;
                }
                double q=d[i]+m[i]*(g+s);
                double f=sol[i]*m[i]*s;
                if(i){q-=off[i]*l[i-1];f-=off[i]*u[i-1];}
                if(q<=0){ok=false;break;}
                if(i+1<n)l[i]=off[i+1]/q;
                u[i]=f/q;
            }
            if(!ok){damping=max(.0001,damping*4);continue;}
            double err=0;
            for(int i=n-1;i>=0;i--){
                if(i+1<n)u[i]-=l[i]*u[i+1];
                err=max(err,std::abs(u[i]-sol[i])/(sol[i]+.01));
            }
            double r=min(1.,1.5/max(.001,err));
            for(int i=0;i<n;i++)sol[i]=max(1.e-13,sol[i]+r*(u[i]-sol[i]));
            if(err<1.e-8&&damping<1.e-7)break;
            damping=damping<1.e-7?0:damping*.19;
        }
        for(int i=1;i<n;i++){
            double h=y[i].h.mid();
            double L=sol[i-1],U=sol[i];
            a[i]=(L-U+t.theta*h*(U*diag[i]-L*diag[i-1]))/((L+U)*.25*(cell[i].len.mid()+cell[i-1].len.mid()));
        }
        return a;
    }
    double pressure(I p,I k)const{
        I b=p.u,d=k.l;need(d.l>0);
        if((4*b*d+sq(z.A)).u<=0)return 0;
        I x=(2*z.A+root(positive(4*sq(z.A)+15*d*b)))/(5*d);
        return max(0.,(sq(sq(x))*(2*d*x-z.A)/3).u);
    }
    I term(int i,I w,I dh)const{
        const auto& b=y[i];
        return b.loss+.5*(t.theta*sq(dh)+sq(w-t.theta*b.h*dh)/(1-t.theta*sq(b.h)));
    }
    // The small end uses zero flux. For the rest take a continuous,
    // piecewise linear flux vanishing at the prescribed ray length.
    double ray(int n,double& edge) {
        Vec w=flux(n);need(w[0]==1&&w[n]==0);
        I cost=fixed-cell[n-1].field;
        edge=0;
        for(int i=0;i<n;i++){
            auto [d,dg,dh,cc,L,R,fee]=cell[i];
            I a=y[i].r,b=y[i+1].r;
            I v1=(y[i+1].g-w[i+1])/b;
            I v0=i==0?v1:(y[i].g-w[i])/a;
            I correction=i==0?I(0):positive(v1-v0)*d/(4*a);
            I base=-I(t.mu)-(I(w[i+1])-w[i])/(2*d);
            I f=v0+term(i,w[i],dh),g=v1+term(i+1,w[i+1],dh);
            I p0=pressure(base+f+correction,y[i].c-cc);
            I p1=pressure(base+g+correction,y[i+1].c-cc);
            I charge=L*p0+R*p1;
            if(i+1==n&&i>0){
                // Replace the final segment by the worst cost per unit
                // length for any interpolation of the last zero.
                I q0=y[i].g/a+term(i,0,dh);
                I q1=y[i+1].g/b+term(i+1,0,dh);
                I p=pressure(base+max({f.u,g.u,q0.u,q1.u})+correction+
                    positive(y[i+1].g/b-y[i].g/a)*d/(4*a),y[i].c);
                I over=4*pi()*sq(b)*d*p-charge;
                // Charge four times the uniform chord error at the right
                // endpoint: the true remainder has factor s*(1-s) <= s.
                I field=sq(y[i].g-dg*a)*sq(d)/(8*sq(a)*b);
                edge=(positive(over)+4*field).u;
            }
            cost=cost+charge;
        }
        return cost.u;
    }
    std::pair<double,double> run(int start) {
        I R=y[start].r;
        // For R' <= R the zero-flux integrand is at most
        // sup_x {9*x^3/(8*r) - (15*c_min/16)*x^5}.
        I k=y[0].c;
        need(t.mu>0 && y[start].g.u<=1);
        need((R*(y[0].loss+sq(z.A)/(I(.25)*k)+t.theta*sq(cell[0].dh)/(2*(1-t.theta*sq(y[start].h))))).u<.125);
        I small=8*pi()*root(positive(R))*pressure(1.125,k*.9375);
        double worst=(fixed-cell[start-1].field+small).u,rad=0;
        double prev=0,infinite=0;
        for(int i=N;i>=start;i--){
            double edge=0,f=ray(i,edge);
            // For lengths beyond the last knot the local price vanishes,
            // but the negative field tail tends to zero. Undo it in full.
            if(i==N){
                infinite=(I(f)+cell[N-1].field).u;
                worst=max(worst,infinite);
            }
            double bound=max(f,prev);
            if(bound>worst){rad=y[i].r.mid();worst=bound;}
            // The next interval is [r_(i-1),r_i].
            prev=(I(f)+edge).u;
        }
        std::printf("rays %.10g %.10g near %.6g\n",worst,infinite,rad);
        return {worst,infinite};
    }
};
