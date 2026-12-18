// Mínimo físico hasta un reloj en el mapa de los impares.
// Recorre orígenes en orden, corta sólo cuando un menor ya cubrió el futuro.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Natural = std::uint64_t;
constexpr std::array<Natural,10> padres = {
    212383,68347,142075,355483,429211,119899,188443,193627,424603,325567
};
constexpr Natural modulo = 589824;
constexpr unsigned mascara = (1u<<20) - 1;

Natural siguiente(Natural n) {
    if (n>(std::numeric_limits<Natural>::max()-1)/3)
        throw std::overflow_error("La rama ya no cabe en 64 bits");
    const Natural w = 3*n+1;
    return w >> __builtin_ctzll(w);
}

struct Prueba {
    Natural a, t;
    unsigned d;
    Natural z, y, menor, corto;
};

int main(int argc, char** argv) {
    if (argc != 3)
        throw std::invalid_argument("Uso: primeras ultimo_d cantidad_t");
    const auto ultimo = std::stoul(argv[1]);
    const auto cantidad = std::stoul(argv[2]);
    if (!ultimo || ultimo>240 || !cantidad || cantidad>1024)
        throw std::invalid_argument("1..240 relojes y 1..1024 parámetros");
    std::vector<Prueba> pruebas;
    std::unordered_map<Natural,std::vector<unsigned>> por_destino;
    std::vector<unsigned char> ver(mascara+1,0);
    Natural tope = 0;
    for (auto a : padres) {
        for (unsigned t=0; t<cantidad; ++t) {
            const auto n = a+modulo*t;
            auto z=siguiente(n), y=z;
            for (unsigned d=1; d<=ultimo; ++d) {
                y=siguiente(y);
                por_destino[y].push_back(pruebas.size());
                ver[(y>>1)&mascara]=1;
                pruebas.push_back({a,t,d,z,y,n,n});
                if (y<n) break;
            }
            tope=std::max(tope,n);
        }
    }
    for (Natural n=1; n<tope; n+=2) {
        auto y=n;
        for (unsigned j=0; j<=3*ultimo+1; ++j) {
            if (ver[(y>>1)&mascara]) {
                auto it=por_destino.find(y);
                if (it!=por_destino.end()) {
                    for (auto id : it->second) {
                        auto& p=pruebas[id];
                        if (j<=3*p.d+1 && n<p.menor) p.menor=n;
                        if (j<=p.d+1 && n<p.corto) p.corto=n;
                    }
                }
            }
            if (y<n || (j && y==n)) break;
            y=siguiente(y);
        }
    }
    std::cout<<"a,t,d,z,y,menor,corto\n";
    for (const auto& p : pruebas)
        std::cout<<p.a<<','<<p.t<<','<<p.d<<','<<p.z<<','<<p.y<<','<<p.menor<<','<<p.corto<<'\n';
}
