// Segunda cuenta para B=100. Una clase por centro impar, sin repetir
// las que pueden usar más de una duración de la referencia.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using N = std::uint64_t;
using G = __uint128_t;
struct Salto { N valor,factor; unsigned peso; };

static Salto tabla(N i,unsigned h) {
    Salto s{i,1,0};
    for (unsigned j=0;j<h;++j) {
        if (s.valor&1) {
            s.valor = 3*s.valor+1;
            s.factor *= 3;
            ++s.peso;
        }
        s.valor >>= 1;
    }
    return s;
}

static bool termina(G m,unsigned s) {
    if (m>(G(1)<<s)) return false;
    unsigned pares=0;
    for (unsigned i=0;i<4*s;++i) {
        if (m==1) return pares==s;
        if (m&1) m=(3*m-1)/2;
        else {
            m/=2;
            if (++pares>s) return false;
        }
        if (m>(G(1)<<(s-pares))) return false;
    }
    return m==1 && pares==s;
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    const unsigned h=std::stoul(argv[1]);
    const N limite=std::stoull(argv[2]);
    // Cada inicio se comprueba hasta h, aun si sólo alcanza el intervalo
    // de interés en el último paso. Aceptar un término requiere r*3^100<2^L.
    if (h<160 || h>195 || limite>100000000000ULL) return 2;
    constexpr unsigned bloque=16, corte=144;
    std::vector<Salto> pasos;
    for (unsigned i=0;i<(1U<<bloque);++i) pasos.push_back(tabla(i,bloque));
    std::array<G,81> tres{};
    tres[0]=1;
    for (unsigned i=1;i<=80;++i) tres[i]=3*tres[i-1];
    std::vector<N> cuenta(h+1);
    // No puede haber un centro a L<=158 pues 2^158 < 3^100.
    for (N r=1;r<=limite;r+=2) {
        G x=r;
        unsigned w=0;
        for (unsigned j=0;j<corte;j+=bloque) {
            if (x>=(G(1)<<110)) throw std::overflow_error("salto");
            auto p=pasos[static_cast<unsigned>(x)&65535];
            x=(x>>bloque)*p.factor+p.valor;
            w+=p.peso;
        }
        for (unsigned j=corte+1;j<=h;++j) {
            if (x>=(G(1)<<120)) throw std::overflow_error("paso");
            if (x&1) { x=3*x+1; ++w; }
            x>>=1;
            if (j<159 || w<=100) continue;
            const unsigned s=w-100;
            // Si s>=81 se tiene 3^s-2^s>2^121.
            if (s<=80 && x<tres[s] && termina(tres[s]-x,s)) ++cuenta[j];
        }
    }
    for (unsigned i=159;i<=h;++i) std::cout<<i<<','<<cuenta[i]<<'\n';
}
