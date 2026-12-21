// F4-58. Lee los bits bajos de t por bifurcación. Tras el último bit
// sólo continúa con t fijo. Las entradas que desborden se entregan a Python.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Entero = std::uint64_t;
using Alto = __uint128_t;
constexpr Entero modulo = 589824;
constexpr int inicio = 16;
constexpr int prefijo = 18;
struct Fila {
    Entero t, x;
    int peso;
    bool pide;
};
int corte(int j) { return 4961*j/7863+1; }

template<typename T>
bool paso(T &x, int &peso, bool &pide, int j, bool signo) {
    const int bit = x & 1;
    const bool exige = signo && (pide || peso == corte(j));
    if (peso+bit < corte(j+1)) return false;
    if (exige && x%3 == 1) {
        if (!bit) return false;
        pide = false;
    } else {
        pide = exige;
    }
    peso += bit;
    x = bit ? (3*x+1)/2 : x/2;
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4 && (argc != 5 || std::string(argv[4]) != "pendiente")) {
        std::cerr << "Uso: ceros padre bits fecha [pendiente]\n";
        return 2;
    }
    const bool signo = argc == 4;
    const Entero r = std::stoull(argv[1]);
    const int bits = std::stoi(argv[2]), fin = std::stoi(argv[3]);
    if (r < 2 || r >= modulo || bits < 0 || bits > 40 || fin < inicio || fin > 8192)
        throw std::invalid_argument("Fuera de rango");
    const int h = std::min({bits, prefijo, fin-inicio});
    Entero x = r;
    int w = 0;
    for (int j=0; j<inicio; ++j) {
        w += x&1;
        x = x&1 ? (3*x+1)/2 : x/2;
    }
    if (x%3 == 0 || w < corte(inicio)) throw std::invalid_argument("Revisar padre");
    // Incluso 9*3^34 cabe en 64 bits. Las cifras restantes se añaden en 128.
    Entero pendiente[inicio+prefijo+1];
    pendiente[0] = 9;
    for (int j=1; j<=inicio+prefijo; ++j) pendiente[j] = 3*pendiente[j-1];
    std::vector<Fila> vivas{{0,x,w,false}};
    for (int k=0; k<h; ++k) {
        std::vector<Fila> nuevas;
        for (auto f:vivas) for (Entero b=0; b<2; ++b) {
            Fila g{f.t+(b<<k), f.x+b*pendiente[f.peso], f.peso, f.pide};
            if (paso(g.x,g.peso,g.pide,inicio+k,signo)) nuevas.push_back(g);
        }
        vivas.swap(nuevas);
    }
    if (signo) std::sort(vivas.begin(),vivas.end(),[](Fila a,Fila b){return a.t<b.t;});
    const Alto seguro = (~Alto(0)-1)/3;
    for (Entero q=0; q<(Entero(1)<<(bits-h)); ++q) {
        for (const auto &f:vivas) {
            Alto y = f.x+Alto(q)*pendiente[f.peso];
            int u = f.peso;
            bool pide = f.pide;
            for (int j=inicio+h; ; ++j) {
                if (j == fin || y > seguro) {
                    std::cout << (f.t+(q<<h)) << ' ' << j << '\n';
                    break;
                }
                if (!paso(y,u,pide,j,signo)) break;
            }
        }
    }
}
