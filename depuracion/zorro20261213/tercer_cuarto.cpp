// Censo de las visitas de paso 9, 27 y 81 veces 2^h en las clases en pie.
// Las máscaras identifican las nueve extensiones por t módulo nueve.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>

using Nat = std::uint64_t;
using Grande = __uint128_t;
constexpr Nat maximo = std::numeric_limits<Nat>::max();
constexpr unsigned todas = 511;
Nat pot[36];
int inverso[31];
int tope;
Nat cuenta[31][11];

unsigned mascaras(Nat n, Nat x, int h, int e, int libres) {
    if (e>libres) return 0;
    // libres=h+4-j; e=w+2-v. Satisface el presupuesto de F de paso 9.
    if (libres && pot[e] <= ((Nat(9)<<libres)>>4)) {
        if (x<n) return todas+1;
        assert((Grande(pot[e])<<4) >= (Grande(9)<<libres));
    }
    if (!e) {
        assert(!libres);
        const unsigned i = ((8-x%9)*inverso[h])%9;
        const Grande y = x+(Grande(i)<<(h+4));
        const Nat t = n+i*(Nat(9)<<h);
        assert(4*y>5 && (4*y-5)%9==0 && (4*y-5)/9<t);
        return 1u<<i;
    }
    if (x%3==0) return 0;
    assert(x<=maximo/2);
    unsigned z=0;
    if (x%3==2) {
        z=mascaras(n,(2*x-1)/3,h,e-1,libres-1);
        if (z>todas) return z;
    }
    if (libres==e) return z;
    return z | mascaras(n,2*x,h,e,libres-1);
}

void recorrer(Nat n, Nat y, int h, int w) {
    if (pot[w] < (Nat(1)<<h)) return;
    if (h==tope) {
        assert((Grande(y)<<(h+3)) < Grande(9)*pot[w]*n);
        unsigned z=mascaras(n,y,h,w+2,h+4);
        ++cuenta[w][z>todas ? 10 : std::popcount(z)];
        return;
    }
    for (int i=0; i<2; ++i) {
        Nat x=y+i*pot[w+2];
        assert(y<=x && x<maximo/3);
        recorrer(n+i*(Nat(9)<<h),x%2 ? (3*x+1)/2 : x/2,h+1,w+x%2);
    }
}

int main(int argc,char **argv) {
    assert(argc==2);
    tope=std::atoi(argv[1]);
    assert(16<=tope && tope<=30);
    pot[0]=1;
    for (int i=1;i<=35;++i) pot[i]=3*pot[i-1];
    for (int h=16;h<=30;++h) {
        for (int i=1;i<=8;++i) if ((Nat(i)<<(h+4))%9==1) inverso[h]=i;
        assert(inverso[h]);
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Nat r;
    int padres=0;
    while (std::cin>>r) {
        assert(r>0 && r<589824);
        Nat y=r;
        int w=0;
        for (int h=1;h<=16;++h) {
            w+=y%2;
            y=y%2 ? (3*y+1)/2 : y/2;
            assert(pot[w]>=(Nat(1)<<h));
        }
        recorrer(r,y,16,w);
        for (int k=0;k<=tope;++k) {
            Nat suma=0;
            for (auto v:cuenta[k]) suma+=v;
            if (!suma) continue;
            std::cout<<r<<' '<<tope<<' '<<k;
            for (auto &v:cuenta[k]) { std::cout<<' '<<v; v=0; }
            std::cout<<'\n';
        }
        if (++padres%500==0) std::cerr<<padres<<'\n';
    }
}
