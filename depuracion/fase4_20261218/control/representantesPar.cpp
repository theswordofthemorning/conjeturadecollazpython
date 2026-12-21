// Método independiente. Para cada z se guardan todas las imágenes hasta
// la primera estrictamente menor. Las posteriores ya se vieron antes.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <utility>

using N = std::uint64_t;
using Visita = std::pair<N, unsigned>;
constexpr N paso = 589824;

N aplicar(N y) {
    // Forma sin producto por tres. Los valores del ensayo son < 2^40.
    assert(y < (N(1) << 60));
    return y/2 + (y & 1)*(y+1);
}

std::vector<Visita> tramos(unsigned limite) {
    std::vector<Visita> v{{1,1},{2,1}};
    v.reserve(4ULL*limite);
    for (unsigned z=2; z<limite; ++z) {
        N y = z;
        while (y >= z) {
            v.emplace_back(y,z);
            y = aplicar(y);
        }
    }
    std::sort(v.begin(),v.end());
    return v;
}

bool libre(const std::vector<Visita>& v, N base, N x) {
    N techo = x+1;
    N ancho = 1;
    while (techo-ancho <= v.back().first) {
        auto it = std::lower_bound(v.begin(),v.end(),Visita{techo-ancho,0U});
        while (it != v.end() && it->first < techo) {
            if (it->second < base) return false;
            ++it;
        }
        assert(techo < (N(1) << 61));
        techo *= 3;
        ancho *= 2;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const int ultimo = std::stoi(argv[1]);
    if (ultimo < 0 || ultimo >= 100) return 2;
    std::vector<unsigned> padres;
    unsigned r;
    while (std::cin >> r) padres.push_back(r);
    assert(padres.size() == 6800);
    std::sort(padres.begin(), padres.end());
    const auto v = tramos(padres.back()+paso*ultimo);
    std::cout << "padre,primer_t,representante,destino16,peso16\n";
    for (auto a : padres) {
        bool hallado = false;
        for (int t=0; t<=ultimo; ++t) {
            N base = a+paso*t;
            unsigned w = 0;
            N x = base;
            for (int j=0; j<16; ++j) {
                w += x & 1;
                x = aplicar(x);
            }
            if (!libre(v,base,x)) continue;
            std::cout << a << ',' << t << ',' << base << ',' << x << ',' << w << '\n';
            hallado = true;
            break;
        }
        assert(hallado);
    }
}
