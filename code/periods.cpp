// Exact certificate for the eight-class multipliers. C++17, no external libraries.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=std::int64_t;
static void check(bool ok){if(!ok) throw std::runtime_error("certificate failed");}
static I inv(I a,I p){
    I n=p-2,u=1;
    while(n){if(n&1)u=u*a%p;a=a*a%p;n>>=1;}
    return u;
}
static void verify(I p,I a,I b){
    check(p%16==7);
    for(I i=2;i*i<=p;i++)check(p%i!=0);
    I h=inv((a*a+b*b)%p,p),u=a*h%p,v=(p-b)*h%p;
    std::vector<std::int8_t> eta(p,-1);
    eta[0]=0;
    for(I t=1;t<=(p-1)/2;t++)eta[t*t%p]=1;
    // g = (a+b*i)^(-1). The first return to the base field verifies
    // the projective order, and the character of this power is the norm test.
    I x=1,y=0;
    std::array<I,8> W{};
    for(I j=0;j<=p;j++){
        if(j>0)check(y!=0);
        W[j%8]+=((j/8)%2?-1:1)*eta[y];
        I nx=(x*u+y*(p-v))%p;
        y=(x*v+y*u)%p;
        x=nx;
    }
    check(y==0&&eta[x]==-1);
    auto [zero,A,B,C,D,f,k,l]=W;
    check(zero==0&&f==-C&&k==B&&l==-A);
    check(2*(A*A+B*B+C*C)+D*D==p);
    check(A*A-C*C+2*A*C+2*B*D==0);
    check(A*B-B*C+B*D+C*D==0);
    std::cout<<p<<"  z=("<<a<<","<<b<<")  W =";
    for(auto t:W)std::cout<<" "<<t;
    std::cout<<"  PASS\n";
}
int main(){
    verify(7,1,2);verify(23,1,2);verify(311,1,4);
    verify(6263,2869,1599);verify(63258551,1,14);
}
