#pragma once
// Independent arithmetic for an optional replay. All endpoint operations,
// roots and pi use MPFR's directed rounding, including conversion to double.
#include <mpfr.h>
namespace directed {
constexpr auto down=MPFR_RNDD, up=MPFR_RNDU;
template<auto op> inline double binary(double x,double y,mpfr_rnd_t rnd){
    MPFR_DECL_INIT(a,64);
    MPFR_DECL_INIT(b,64);
    mpfr_set_d(a,x,rnd); mpfr_set_d(b,y,rnd);
    op(a,a,b,rnd);
    return mpfr_get_d(a,rnd);
}
inline double radical(double x,int n,mpfr_rnd_t rnd){
    MPFR_DECL_INIT(a,64);
    mpfr_set_d(a,x,rnd);
    if(n==2)mpfr_sqrt(a,a,rnd);
    else mpfr_rootn_ui(a,a,n,rnd);
    return mpfr_get_d(a,rnd);
}
}
inline I operator+(I a,I b){
    return {directed::binary<mpfr_add>(a.l,b.l,MPFR_RNDD),directed::binary<mpfr_add>(a.u,b.u,MPFR_RNDU)};
}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
    auto down=[](double x,double y){return directed::binary<mpfr_mul>(x,y,MPFR_RNDD);};
    auto high=[](double x,double y){return directed::binary<mpfr_mul>(x,y,MPFR_RNDU);};
    if(a.u<0){a=-a;b=-b;}
    if(a.l>=0)return {down(b.l<0?a.u:a.l,b.l),high(b.u>0?a.u:a.l,b.u)};
    if(b.l>=0)return {down(a.l,b.u),high(a.u,b.u)};
    if(b.u<=0)return {down(a.u,b.l),high(a.l,b.l)};
    return {min(down(a.l,b.u),down(a.u,b.l)),max(high(a.l,b.l),high(a.u,b.u))};
}
inline I operator/(I a,I b){
    need(b.l>0);
    return {directed::binary<mpfr_div>(a.l,a.l<0?b.l:b.u,MPFR_RNDD),
            directed::binary<mpfr_div>(a.u,a.u>0?b.l:b.u,MPFR_RNDU)};
}
inline I nth(I x,int n){
    need(x.l>=0&&n>0);
    return {directed::radical(x.l,n,MPFR_RNDD),directed::radical(x.u,n,MPFR_RNDU)};
}
inline I root(I x){return nth(x,2);}
inline I pi(){
    static const I value=[](){
        MPFR_DECL_INIT(a,64);
        mpfr_const_pi(a,MPFR_RNDD);
        double lo=mpfr_get_d(a,MPFR_RNDD);
        mpfr_const_pi(a,MPFR_RNDU);
        return I(lo,mpfr_get_d(a,MPFR_RNDU));
    }();
    return value;
}
