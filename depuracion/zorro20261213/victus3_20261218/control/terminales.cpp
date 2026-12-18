// Enumera índices con test directo e inversa impar aún abiertos en fecha L.
// Se mide desde X. La comparación es siempre con P(t), no con X(t).
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Grande = __uint128_t;
using Indice = std::uint64_t;

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const Indice n = std::stoull(argv[1]);
    const auto limite = std::stoull(argv[2]);
    if (n == 0 || n > (Indice(1)<<32) || limite > 90)
        throw std::invalid_argument("Corte fuera del rango implementado");
    for (Indice t=0; t<n; ++t) {
        const Grande p = 212383 + 589824*t;
        Grande y = 574085 + 1594323*t;
        for (unsigned i=0;; ++i) {
            if (y<p || (2*y < 3*p+1 && y%3==2)) break;
            if (i==limite) {
                std::cout << t << '\n';
                break;
            }
            y = (y%2 ? 3*y+1 : y) / 2;
        }
    }
}
