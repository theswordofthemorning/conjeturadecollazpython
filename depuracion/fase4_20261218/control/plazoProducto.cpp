// Para X=3*2^h, recorre todas las palabras que conservan precio
// mayor que uno hasta la fecha 27. El resto se trata por desigualdad.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <vector>

namespace {
using Natural = std::uint64_t;
using Ancho = unsigned __int128;
constexpr int corte = 27;
constexpr int paquete = 12;
constexpr int bajo = 1 << 17;
constexpr Natural modulo = Natural{1} << corte;
constexpr Natural mascara = (1 << paquete)-1;
struct Hoja { Natural resto, final, potencia; };
std::vector<Hoja> hojas;
std::array<Natural, 1 << paquete> escalas{}, centros{};
std::array<int, bajo> demoras{};

void palabras(int j, Natural r, Natural y, Natural g) {
    if (j > 0 && g <= (Natural{1} << j)) return;
    if (j == corte) {
        hojas.push_back({r, y, g});
        return;
    }
    for (int bit=0; bit<2; ++bit) {
        const Natural z = y+bit*g;
        palabras(j+1, r+(Natural{bit == 1} << j),
                 z%2 ? (3*z+1)/2 : z/2, z%2 ? 3*g : g);
    }
}

void preparar() {
    for (int i=0; i<(1 << paquete); ++i) {
        Natural y=i, g=1;
        for (int j=0; j<paquete; ++j) {
            if (y%2) {
                y=3*y+1;
                g*=3;
            }
            y/=2;
        }
        centros[i]=y;
        escalas[i]=g;
    }
    for (int i=2; i<bajo; ++i) {
        Natural x=i;
        int d=0;
        do {
            if (x > (std::numeric_limits<Natural>::max()-1)/3 || ++d>1024)
                throw std::runtime_error("tabla baja");
            x=x%2 ? (3*x+1)/2 : x/2;
        } while (x>=static_cast<Natural>(i));
        demoras[i]=d+demoras[x];
    }
}

int largo(Ancho y, int d) {
    while (y>=bajo) {
        const int i=y&mascara;
        if (d>1024 || (y >> paquete) > ((~Ancho{0})-centros[i])/escalas[i])
            std::abort();
        y=(y >> paquete)*escalas[i]+centros[i];
        d+=paquete;
    }
    return d+demoras[static_cast<int>(y)];
}

inline int fecha(Natural y) {
    int d=corte;
    while (y>=bajo) {
        if (d>1024) std::abort();
        if (y>=(Natural{1} << 56)) return largo(y,d);
        const int i=y&mascara;
        // (3/2)^12 < 130. Con y < 2^56 el producto y la suma caben.
        y=(y >> paquete)*escalas[i]+centros[i];
        d+=paquete;
    }
    return d+demoras[y];
}
}

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    const int h=std::atoi(argv[1]), trabajadores=std::atoi(argv[2]);
    if (h<corte || h>42 || trabajadores<1 || trabajadores>12) return 2;
    const Natural inicio=std::strtoull(argv[3],nullptr,10);
    if (inicio<(1u<<20) || inicio>=(Natural(3)<<h)) return 2;
    preparar();
    palabras(0,0,0,1);
    const Natural fin=Natural{3} << h;
    const Natural vueltas=fin/modulo;
    Natural suma=0, impares=0, total=0;
    int maximo=0;
    #pragma omp parallel for num_threads(trabajadores) schedule(dynamic,256) reduction(max:maximo) reduction(+:suma,impares,total)
    for (std::size_t i=0; i<hojas.size(); ++i) {
        const auto p=hojas[i];
        Natural y=p.final;
        for (Natural t=0; t<vueltas; ++t,y+=p.potencia) {
            const Natural x=p.resto+modulo*t;
            if (x<inicio) continue;
            const int d=fecha(y);
            if (d>1024) std::abort();
            maximo=std::max(maximo,d);
            suma+=d;
            impares+=d%2;
            ++total;
        }
    }
    std::printf("h=%d inicio=%llu fin_exclusivo=%llu corte=%d clases=%zu\n",
                h,(unsigned long long)inicio,(unsigned long long)fin,corte,hojas.size());
    std::printf("probados=%llu plazo=%d suma=%llu fechas_impares=%llu\n",
                (unsigned long long)total,maximo,(unsigned long long)suma,
                (unsigned long long)impares);
}
