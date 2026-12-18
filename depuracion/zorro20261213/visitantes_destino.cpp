// Consultas de hojas por visitas de T. No se construye la red de incidencias.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>

using N = std::uint64_t;
constexpr N tope = std::numeric_limits<N>::max();

N paso(N x) {
    if (!(x&1)) return x/2;
    if (x > (tope-1)/3) throw std::overflow_error("paso");
    return (3*x+1)/2;
}

N valor(int v) {
    N k = v/2;
    return v%2 ? 81*k+20 : 9*k+2;
}

bool elegido(int v) {
    int k = v/2, r = k%8;
    if (v%2) return r==3 || r==5 || r==7;
    return k==0 || (k%9!=2 && (r==1 || r==5 || r==7));
}

int limite(N x) {
    int d = 0;
    while (x>1) {
        if (!(x&1)) {
            x /= 2;
            ++d;
        } else if (x%4==1) {
            x = paso(x)/2;
            d += 2;
        } else {
            if (x==tope) throw std::overflow_error("orden");
            int r = std::countr_zero(x+1);
            if ((((x+1)>>r)%4)*(r%2 ? 3 : 1)%4!=1) return d+r;
            x /= 2;
            ++d;
        }
    }
    return d;
}

N destino(N t) {
    if (t==0 || t==tope) throw std::invalid_argument("terminal");
    N f = t+1;
    while (!(f&1)) {
        if (f/2 > tope/3) throw std::overflow_error("fuente");
        f = f/2*3;
    }
    if (f%36!=27) throw std::invalid_argument("fuente");
    return 27*(f/36)+20;
}

struct Visita {
    int bruto = -1, menor = -1, fecha = -1, lugar = -1, ordinaria = -1;
    std::array<int,4> capas{-1,-1,-1,-1};
    void agregar(int v, int j, int orden, int H) {
        if (bruto<0) bruto = v;
        if (!elegido(v)) return;
        if (menor<0) { menor = v; fecha = j; lugar = orden; }
        if (ordinaria<0 && j<=H+2) ordinaria = v;
        for (int i=orden; i<4; ++i) if (capas[i]<0) capas[i] = v;
    }
};

int main(int argc, char **argv) {
    if (argc!=3 && argc!=4)
        throw std::invalid_argument("altura, fichero de terminales y salida opcional de lados");
    std::ofstream lados;
    if (argc==4) {
        lados.open(argv[3]);
        if (!lados) throw std::runtime_error("lados");
    }
    int h = std::stoi(argv[1]);
    if (h<13 || h>21) throw std::invalid_argument("altura");
    int L = 2<<h, H = 6*h/5;
    std::ifstream archivo(argv[2]);
    std::map<N, Visita> consultas;
    std::unordered_map<N, Visita*> indice;
    N t;
    while (archivo>>t) {
        auto &fila = consultas[t];
        if (t==1) fila.agregar(0,0,0,H);
        else if (!indice.emplace(destino(t), &fila).second)
            throw std::invalid_argument("repetida");
    }
    if (!archivo.eof() || indice.empty()) throw std::invalid_argument("consultas");
    for (int v=0; v<2*L; ++v) {
        N x = valor(v);
        int fin = H+2, orden = 0;
        bool toca = false;
        for (int j=0; j<=fin; ++j) {
            if (j==H) fin += limite(x);
            if (j>=2 && x%27==20) {
                auto it = indice.find(x);
                if (it!=indice.end()) {
                    it->second->agregar(v,j,orden,H);
                    toca = true;
                }
                ++orden;
            }
            if (x==1 || x==2) break;
            if (j<fin) x = paso(x);
        }
        if (toca && argc==4) lados << v << '\n';
    }
    if (argc==4 && !lados) throw std::runtime_error("escribir lados");
    for (const auto &[s, f]: consultas) {
        std::cout << s << ' ' << f.bruto << ' ' << f.menor << ' ' << f.fecha
                  << ' ' << f.lugar << ' ' << f.ordinaria;
        for (auto v: f.capas) std::cout << ' ' << v;
        std::cout << '\n';
    }
    if (!std::cout) throw std::runtime_error("salida");
}
