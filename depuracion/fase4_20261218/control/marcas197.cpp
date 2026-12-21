// Comprobación directa de impares que llevan a 2 por F. Aritmética exacta.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Ancho = __uint128_t;
using Entero = std::uint64_t;

int ceros(Ancho v) {
    assert(v);
    if (Entero(v)) return __builtin_ctzll(Entero(v));
    return 64+__builtin_ctzll(Entero(v >> 64));
}

int evaluar(Entero m, int peso, int maximo) {
    Ancho v=m;
    int pares=0;
    for (int i=1; i<=peso; ++i) {
        if (v==1 || v==5 || v==17) return -1;
        assert(v%2==1 && (v>>126)==0);
        v=(3*v-1)/2;
        int e=ceros(v);
        v>>=e;
        pares+=e;
        if (i==peso && e>0 && v==1) return pares-1;
        if (pares>maximo) return -1;
    }
    return -1;
}

int main(int argc, char** argv) {
    if (argc!=4) return 2;
    const int peso=std::stoi(argv[1]), maximo=std::stoi(argv[2]);
    const Entero tope=std::stoull(argv[3]);
    assert(1<=peso && peso<=300 && 0<=maximo && maximo<=200 && tope<(1ULL<<40));
    std::vector<std::pair<int,Entero>> rutas;
    #pragma omp parallel for schedule(dynamic,16384)
    for (Entero m=3; m<=tope; m+=2) {
        int e=evaluar(m,peso,maximo);
        if (e>=0 && e<=maximo) {
            #pragma omp critical
            rutas.emplace_back(e,m);
        }
    }
    std::sort(rutas.begin(),rutas.end());
    std::cout<<"pares,m\n";
    for (auto [e,m]:rutas) std::cout<<e<<','<<m<<'\n';
}
