// Para cada intervalo [u,v), entrega los z impares en los que hace
// falta revisar directamente T^L z. Si desborda un bloque se delega.
// Las demás entradas llegan a 1 a más tardar en la fecha L.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using N = std::uint64_t;
constexpr unsigned bits = 11;
constexpr unsigned tam = 1U << bits;
constexpr N chico = 1U << 24;

struct Avance {
    unsigned factor;
    unsigned resto;
};
std::array<Avance,tam> bloques;
std::vector<unsigned short> tiempos(chico);

N paso(N x) {
    assert(x < (N(1) << 62));
    return x%2 ? (3*x+1)/2 : x/2;
}

void iniciar() {
    for (unsigned i=0; i<tam; ++i) {
        N y=i;
        unsigned k=1;
        for (unsigned j=0; j<bits; ++j) {
            if (y%2) k*=3;
            y=paso(y);
        }
        assert(y < k && k <= 177147);
        bloques[i] = {k,static_cast<unsigned>(y)};
    }
    for (unsigned x=2; x<chico; ++x) {
        N y=x;
        unsigned k=0;
        do {
            y=paso(y);
            ++k;
        } while (x<=y);
        k+=tiempos[y];
        assert(k<=441);
        tiempos[x]=k;
    }
    assert(*std::max_element(tiempos.begin(), tiempos.end())==441);
}

bool revisar(N y, unsigned l) {
    while (y >= chico) {
        if (y >= (N(1)<<57) || l < bits) return true;
        // y < 2^57. Cada nuevo valor es menor que 177147*2^46.
        const auto a=bloques[y&(tam-1)];
        y=(y>>bits)*a.factor+a.resto;
        l-=bits;
    }
    return l<441 && l<tiempos[y];
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    iniciar();
    unsigned l=0, anterior=0;
    N u,v,total=0,pendientes=0,cota=0;
    while (std::cin>>l>>u>>v) {
        assert(l>=anterior && 0<u && u<v && v<(N(1)<<50));
        if (anterior!=l) {
            if (anterior) std::cerr << anterior << ',' << total << ',' << pendientes << '\n';
            total=pendientes=cota=0;
        }
        assert(cota<u);
        cota=v;
        anterior=l;
        for (N z=u|1; z<v; z+=2) {
            ++total;
            if (revisar(z,l)) {
                ++pendientes;
                std::cout << l << ' ' << z << '\n';
            }
        }
    }
    assert(std::cin.eof() && anterior);
    std::cerr << anterior << ',' << total << ',' << pendientes << '\n';
}
