// Un bit por sitio pequeño. Consultar ambos prefijos antes de añadirlos.
// Se emiten sólo los índices pendientes para la inducción simultánea.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Valor = std::uint64_t;
using Id = std::uint32_t;

struct Union {
    std::vector<bool> bajo;
    std::unordered_set<Valor> alto;

    explicit Union(Valor n) : bajo(256*n) {}
    bool contiene(Valor z) const {
        return z<bajo.size() ? bajo[z] : alto.count(z)>0;
    }
    void incluir(Valor z) {
        if (z<bajo.size()) bajo[z]=true;
        else alto.insert(z);
    }
};

struct Prefijo {
    std::vector<Valor> sitios;
    bool libre;
    void llenar(Valor n, Valor x, Id H, const Union& anteriores) {
        sitios.clear();
        libre=true;
        for (Id i=0; i<=H; ++i) {
            sitios.push_back(n);
            if (n<x/12 || anteriores.contiene(n)) libre=false;
            if (i==H) break;
            if (n>(std::numeric_limits<Valor>::max()-1)/3) throw std::overflow_error("T");
            n=n%2 ? (3*n+1)/2 : n/2;
        }
    }
    bool toca(const Prefijo& otro) const {
        for (auto z : sitios) {
            if (std::find(otro.sitios.begin(),otro.sitios.end(),z)!=otro.sitios.end())
                return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc!=4) throw std::invalid_argument("altura plazo salida");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    if (h<0 || h>21 || H<0 || H>80) throw std::invalid_argument("intervalo");
    std::ofstream salida(argv[3]);
    salida.exceptions(std::ios::badbit|std::ios::failbit);
    Id n=1u<<h;
    Prefijo p,q;
    Union anteriores(n);
    Id total=0, dobles=0, directas=0;
    for (Id k=0; k<2*n; ++k) {
        Valor x=9*k+2;
        p.llenar(x,x,H,anteriores);
        q.llenar(9*x+2,x,H,anteriores);
        if (k>=n && (p.libre || q.libre)) {
            bool d=p.toca(q), doble=p.libre && q.libre;
            if (doble || !d) {
                salida<<k<<" "<<p.libre<<" "<<q.libre<<" "<<d<<"\n";
                ++total;
                if (doble) ++dobles;
                if (d) ++directas;
            }
        }
        for (auto z : p.sitios) anteriores.incluir(z);
        for (auto z : q.sitios) anteriores.incluir(z);
    }
    std::cout<<h<<" "<<H<<" pendientes "<<total<<" dobles "<<dobles<<" con_reunion "<<directas<<"\n";
}
