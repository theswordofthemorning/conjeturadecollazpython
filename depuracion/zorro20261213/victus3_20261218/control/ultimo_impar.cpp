// Cota inferior independiente. Cada nodo representa la raíz o el
// instante inmediatamente posterior a una inversión impar. La cola
// de duplicaciones se resuelve de una vez por un diccionario de restos.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <algorithm>

using Entero = __uint128_t;
using Conteo = std::uint64_t;
constexpr unsigned modulo = 1594323;
constexpr unsigned origen = 574085;

std::string decimal(Entero x) {
    std::string s;
    do {
        s.push_back(char('0' + x % 10));
        x /= 10;
    } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

struct Inversor {
    unsigned plazo;
    Entero meta;
    std::vector<int> cola;
    std::vector<Conteo> altas;
    std::map<Entero, unsigned> entradas;

    Inversor(unsigned h, Entero y) : plazo(h), meta(y), cola(modulo,-1), altas(h+1,0) {
        if (h > 59 || !y || y >= (Entero(1)<<62) || y % 3 == 0)
            throw std::invalid_argument("Se exige una unidad positiva inferior a 2^62 y plazo hasta 59");
        unsigned r = origen;
        for (unsigned j = 0; j <= h; ++j) {
            assert(cola[r] == -1);
            cola[r] = int(j);
            r = (r + (r%2)*modulo) / 2;
        }
    }

    void examinar(Entero x, unsigned fecha) {
        ++altas[fecha];
        int k = cola[x % modulo];
        if (k >= 0 && fecha + unsigned(k) <= plazo) {
            Entero n = x << unsigned(k);
            assert(n % modulo == origen);
            Entero t = (n - origen) / modulo;
            Entero z = origen + t*modulo;
            for (unsigned i = 0; i < fecha + unsigned(k); ++i)
                z = (z%2 ? 3*z+1 : z) / 2;
            assert(z == meta);
            auto dato = entradas.emplace(t,fecha+unsigned(k));
            if (!dato.second) dato.first->second = std::min(dato.first->second,fecha+unsigned(k));
        }
        // Si x equivale a 2 mod 3, la primera inversión impar es posible
        // en una fecha impar. En el otro caso la fecha es par.
        for (unsigned d = x%3==2 ? 1 : 2; d + fecha <= plazo; d+=2) {
            Entero numerador = (x<<d)-1;
            assert(numerador%3==0);
            if (numerador%9) examinar(numerador/3,fecha+d);
        }
    }

    void resumir() {
        examinar(meta,0);
        Conteo niveles = 0, acumulada = 0;
        for (unsigned j=0; j<=plazo; ++j) {
            niveles += altas[j];
            acumulada += niveles;
            if (j+1>=plazo)
                std::cout << "hasta " << j << " nodos físicos " << acumulada
                          << " comprimidos " << niveles << "\n";
        }
        for (auto [t,j] : entradas)
            std::cout << "t " << decimal(t) << " fecha " << j << "\n";
    }
};

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    auto plazo = std::stoull(argv[2]);
    if (plazo>59) return 2;
    Inversor(static_cast<unsigned>(plazo),std::stoull(argv[1])).resumir();
}
