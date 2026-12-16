// Primera salida de una pareja aislada. Sólo se registran los sitios
// de los índices buscados. Las visitas anteriores se insertan en orden.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using Valor=std::uint64_t;
using Id=std::uint32_t;

Valor paso(Valor z) {
    if (z>(std::numeric_limits<Valor>::max()-1)/3) throw std::overflow_error("T");
    return z%2 ? z+(z+1)/2 : z/2;
}

struct Visita {
    Id j=std::numeric_limits<Id>::max();
    Valor b=0;
};

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("pendientes tope salida");
    int H=std::stoi(argv[2]);
    if (H<0 || H>200) throw std::invalid_argument("tope");
    Id tope=H, k, p, q, d;
    std::ifstream entrada(argv[1]);
    if (!entrada) throw std::invalid_argument("entrada");
    std::ofstream salida(argv[3]);
    salida.exceptions(std::ios::badbit|std::ios::failbit);
    std::unordered_map<Valor,Visita> sitios;
    std::vector<Id> casos;
    while (entrada>>k>>p>>q>>d) {
        if (!p || !q) continue;
        if (k>=(1u<<22) || (!casos.empty() && casos.back()>=k)) throw std::invalid_argument("k");
        casos.push_back(k);
        for (Valor a : {9*k+2,81*k+20}) {
            Valor z=a;
            for (Id i=0; i<=tope; ++i) {
                sitios.try_emplace(z);
                if (z<(9*k+2)/12 || i==tope) break;
                z=paso(z);
            }
        }
    }
    if (!entrada.eof()) throw std::invalid_argument("fila");
    Id m=0;
    for (auto n : casos) {
        for (; m<n; ++m) {
            for (Valor b : {9*m+2,81*m+20}) {
                Valor z=b;
                for (Id j=0; j<=tope; ++j) {
                    auto it=sitios.find(z);
                    if (it!=sitios.end() && it->second.j>j) it->second={j,b};
                    if (j==tope || z==1) break;
                    z=paso(z);
                }
            }
        }
        std::array<Valor,6> mejor={tope+1,0,0,0,0,0};
        for (Valor a : {9*n+2,81*n+20}) {
            Valor z=a;
            for (Id i=0; i<=tope && i<=mejor[0]; ++i) {
                const auto& v=sitios.at(z);
                if (z<(9*n+2)/12) {
                    mejor=std::min(mejor,{i,a,i,0,0,z});
                    break;
                }
                if (v.b) mejor=std::min(mejor,{std::max(i,v.j),a,i,v.b,v.j,z});
                if (i<tope) z=paso(z);
            }
        }
        salida<<n;
        for (auto t : mejor) salida<<" "<<t;
        salida<<"\n";
    }
}
