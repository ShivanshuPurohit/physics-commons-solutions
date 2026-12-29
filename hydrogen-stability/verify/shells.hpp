#pragma once
#include "bounds.hpp"

// A radial decreasing profile is replaced by its average on each shell.
// e controls the cost of averaging, tail bounds the cost per omitted unit mass.
struct Grid {
    vector<double> r{0},t{0};
    vector<I> m,inv,wt,diag;
    int N;
    I nerr;
    Grid(const XC& c,I M,double e,double tail) {
        I n=c.n;
        double R=1./1024;
        r.push_back(R);
        // Coulomb energy inside the first shell, using Holder
        I inside=I(5)/14*nth(powi(M,6)*powi(4*pi()/3,4)*powi(R,7),5);
        I hnorm=n+nth(cube(M)*4,5)*I(4)/5; // integral on [0,1] of .8 s^(-.2) rho
        nerr=inside/n+e;
        for(;;){
            I X=R,S=ballvol(X);
            I mass(0,min(n.u,nth(cube(M)*sq(S),5).u));
            if(X.l>2*c.a.u && (n*(4*pi()/5)*sq(c.a)/ballvol(X-2*c.a)).u<=tail) break;
            I H=S.l>=1 ? S : nth(powi(S,4),5);
            I budget=32*pi()*powi(X,4)*e*n*H/hnorm;
            double Y=std::cbrt((S.l+std::sqrt(budget.l/mass.u)*.9999)*.75/pi().u);
            need(Y>R && (sq(ballvol(Y)-S)*mass).u<budget.l);
            r.push_back(Y);
            R=Y;
        }
        N=int(r.size())-1;
        for(int i=0;i<N;i++){
            I x=r[i],y=r[i+1],vol=(cube(y)-cube(x))/3;
            m.push_back(4*pi()*vol); inv.push_back((sq(y)-sq(x))/(2*vol));
            wt.push_back(i?(inv[i]-I(1)/y)/(I(1)/x-I(1)/y):I(0));
            // average inverse max radius on the diagonal block
            diag.push_back((I(2)/3)*((powi(y,5)-powi(x,5))/5-cube(x)*(sq(y)-sq(x))/2)/sq(vol));
        }
        for(int j=1;j<=640;j++)t.push_back(j/512.);
        while(t.back()<40)t.push_back(t.back()*1.017);
    }
};

// Enclose the primitive of d times q or H, using convexity. Index 0 is
// Q(z,w)/z, index 1 is its unnormalized density derivative dQ/dz.
struct Primitive {
    const vector<double>& x;
    vector<I> y,prefix,err;
    Primitive(const vector<double>& x,const XC &c,double t,int h):x(x),y(x.size()),prefix(x.size()),err(x.size()){
        I B=c.k*c.scale*sq(t);
        for(size_t j=0;j<x.size();j++){
            I d=x[j];y[j]=rS(d,c.a);
            if(t>0&&j>0){
                I f=positive(1-I(3)/10*y[j]/(d*B));
                I q=1-f*root(f)*(h?I(1):f);
                y[j]=positive(y[j]-d*B*c.lambda*(h?I(10)/9:I(2)/3)*q);
            }
        }
        for(size_t j=1;j<x.size();j++){
            I v=I(x[j])-x[j-1];
            prefix[j]=prefix[j-1]+v*(y[j-1]+y[j])/2;
            I s=j+1<x.size()?(y[j+1]-y[j])/(I(x[j+1])-x[j]):I(0);
            err[j]=err[j-1]+positive((y[j-1]-y[j]+s*v)*v/2);
        }
    }
    I at(double d,int j)const{
        if(j==int(x.size())-1)return prefix[j];
        I v=I(d)-x[j];
        return prefix[j]+v*(y[j]+(y[j+1]-y[j])*v/(2*(I(x[j+1])-x[j])));
    }
    I angular(I a,I b)const{
        if(b.u<a.u)std::swap(a,b);
        need(a.l>0);
        double l=max(0.,(b-a).l),u=(b+a).u;
        if(l>=x.back())return 0;
        int i=int(std::upper_bound(x.begin(),x.end(),l)-x.begin())-1;
        int j=int(std::upper_bound(x.begin(),x.end(),u)-x.begin())-1;
        I delta=at(u,j)-at(l,i);
        // Change in the integration endpoints. Both radial functions are <= 1.
        I de=err[min(j+1,int(x.size())-1)]-err[i]+(b+a).u-I((b+a).l)+((b-a).u-I((b-a).l));
        return positive(delta-I(0,de.u))/(2*a*b);
    }
};

struct Cell {
    float l,u;
    Cell()=default;
    explicit Cell(I x):l(std::nextafterf(float(x.l),-INFINITY)),u(std::nextafterf(float(x.u),INFINITY)){
        need(l<=x.l && u>=x.u);
    }
    I range()const{return {l,u};}
};
struct Entry{Cell q,h;};
struct Table : Grid {
    vector<Entry> coeff;
    const Entry& at(int i,int j,int k)const{
        if(i<j)std::swap(i,j);
        return coeff[size_t(k)*N*(N+1)/2+i*(i+1)/2+j];
    }
    Table(const XC& c,I M,double e,double tail):Grid(c,M,e,tail),coeff(t.size()*N*(N+1)/2){
        std::fprintf(stderr,"shells %d levels %zu radius %.4g loss <= %.7g\n",N,t.size(),r.back(),nerr.u);
        vector<double> d{0,1.e-8};
        while(d.back()<=2*c.a.u)d.push_back(d.back()*1.002);
        vector<I> knot(N+1),mean(N);
        for(int i=0;i<N;i++){
            knot[i+1]=r[i+1];mean[i]=I(1)/inv[i];
        }
        knot[0]=knot[1];
        for(int k=0;k<int(t.size());k++)for(int h=0;h<=1;h++){
            Primitive P(d,c,t[k],h);
            vector<I> a((N+1)*(N+1));
            for(int i=0;i<=N;i++)for(int j=0;j<=i;j++){
                I v=I(1)/knot[i]-P.angular(knot[i],knot[j]);
                a[i*(N+1)+j]=a[j*(N+1)+i]=positive(v);
            }
            for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
                const I* v=&a[i*(N+1)+j];
                I low=wt[i]*(wt[j]*v[0]+(1-wt[j])*v[1])+(1-wt[i])*(wt[j]*v[N+1]+(1-wt[j])*v[N+2]);
                I C=i==j?diag[i]:inv[i];
                I high=inv[i]-P.angular(mean[i],mean[j]);
                I range(max(0.,(C-high).l),min(C.u,(C-low).u));
                Entry& E=coeff[size_t(k)*N*(N+1)/2+i*(i+1)/2+j];
                (h?E.h:E.q)=Cell(range);
            }
        }
    }
};
