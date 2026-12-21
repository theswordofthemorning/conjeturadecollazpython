// Segunda vía. Ignora el signo. Procesa 13 pasos a la vez y compara
// sólo al final de cada bloque, antes de revisar los candidatos en Python.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Ancho = __uint128_t;
using Natural = std::uint64_t;
constexpr int L = 13;
constexpr int B = 1<<L;
struct Efecto { unsigned impares; Natural termino, factor; };
Efecto aplicar(Natural x, int h) {
    Efecto a{0,x,1};
    for (int i=0; i<h; ++i) {
        if (a.termino%2 == 1) {
            a.factor *= 3;
            a.termino += 2*a.termino+1;
            ++a.impares;
        }
        a.termino /= 2;
    }
    return a;
}
}
int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "Uso: bloquesCeros padre bits fecha\n";
        return 2;
    }
    const Natural r = std::stoull(argv[1]);
    const int bits = std::stoi(argv[2]), H = std::stoi(argv[3]);
    if (r<2 || r>=589824 || bits<0 || bits>40 || H<16 || H>8192)
        throw std::invalid_argument("Fuera de rango");
    std::array<Efecto,B> tabla;
    for (int i=0; i<B; ++i) tabla[i]=aplicar(i,L);
    int k=std::min(22,std::min(bits,H-16));
    if (H-16-k>=L) k-=(L-((H-16-k)%L))%L;
    if (k<0) k=0;
    const int j0 = 16+k;
    const Ancho seguro = Ancho(1)<<117;
    std::vector<unsigned> minimo(H+1);
    for (int j=1; j<=H; ++j) minimo[j]=4961*j/7863+1;
    for (Natural u=0; u<(Natural(1)<<k); ++u) {
        Ancho x=r+589824*u;
        Natural factor=9;
        unsigned a=0;
        for (int j=1; j<=j0; ++j) {
            if (x%2) {
                x=x*3+1;
                ++a;
                factor*=3;
            }
            x/=2;
            if (j>=16 && a<minimo[j]) break;
        }
        if (a<minimo[j0]) continue;
        for (Natural v=0; v<(Natural(1)<<(bits-k)); ++v) {
            Ancho y=x+Ancho(factor)*v;
            unsigned w=a;
            int j=j0;
            while (j+L<=H && y<seguro) {
                const Efecto &b=tabla[y&(B-1)];
                w+=b.impares;
                j+=L;
                if (w<minimo[j]) break;
                y=(y>>L)*b.factor+b.termino;
            }
            if (w>=minimo[j]) std::cout << (u+(v<<k)) << ' ' << j << '\n';
        }
    }
}
