// Control de firmeza por saldo entero. C++17. Uso: programa D bloques [parte total].
// Las longitudes alcanzadas son D+12*j. La equivalencia del test
// 1054*w >= 665*d con 3^w >= 2^d se coteja en Python para todo d usado.
// Aquí se ensayan los bits altos en orden natural, sin invertir residuos.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using N = uint64_t;
using L = __uint128_t;
constexpr unsigned ancho = 12, salto = 1U << ancho;
struct Bloque {
    int perdida = 0, cambio = 0;
    unsigned factor = 1, salida = 0;
};

struct Cuenta {
    N cuantos = 0, menor = numeric_limits<N>::max();
    void admite(N n) {
        ++cuantos;
        if (n < menor) menor = n;
    }
};

static void paso(unsigned& y, int& saldo, unsigned& factor) {
    saldo -= 665;
    if (y % 2) {
        saldo += 1054;
        factor *= 3;
        y = 3*y + 1;
    }
    y /= 2;
}

static void recorre(unsigned D, unsigned bloques, unsigned parte, unsigned partes) {
    array<Bloque, salto> tabla{};
    for (unsigned r = 0; r < salto; ++r) {
        auto& f = tabla[r];
        f.salida = r;
        for (unsigned d = 0; d < ancho; ++d) {
            paso(f.salida, f.cambio, f.factor);
            f.perdida = max(f.perdida, -f.cambio);
        }
    }
    vector<Cuenta> datos(bloques + 1);
    unsigned h = D - 2*ancho;
    N total = 0, pre = 0;
    for (unsigned n = 0; n < (1U << h); ++n) {
        N y = n, factor = 1;
        int saldo = 0;
        for (unsigned d = 0; d < h && saldo >= 0; ++d) {
            saldo -= 665;
            if (y % 2) {
                saldo += 1054;
                factor *= 3;
                y = 3*y + 1;
            }
            y /= 2;
        }
        if (saldo < 0 || pre++ % partes != parte) continue;
        for (unsigned u = 0; u < salto; ++u) {
            N z = y + factor*u;
            const auto& f = tabla[z%salto];
            if (saldo < f.perdida) continue;
            ++total;
            N a = (z/salto)*f.factor + f.salida;
            N k = factor*f.factor;
            N i = n+(N(u)<<h);
            int b = saldo + f.cambio;
            for (unsigned v = 0; v < salto; ++v, a += k) {
                const auto& g = tabla[a%salto];
                if (b < g.perdida) continue;
                N x = i + (N(v)<<(h+ancho));
                datos[0].admite(x);
                L actual = L(a/salto)*g.factor + g.salida;
                int s = b + g.cambio;
                for (unsigned j = 1; j <= bloques; ++j) {
                    const auto& t = tabla[actual%salto];
                    if (s < t.perdida) break;
                    datos[j].admite(x);
                    if ((actual >> 112) != 0) throw overflow_error("Paso");
                    actual = (actual/salto)*t.factor + t.salida;
                    s += t.cambio;
                }
            }
        }
    }
    cerr << "d=" << D-ancho << " firmes=" << total << '\n';
    cout << "bits,altura,firmes,primero\n";
    for (unsigned j = 0; j <= bloques; ++j) {
        const auto& f = datos[j];
        cout << D << ',' << D+ancho*j << ',' << f.cuantos << ',';
        if (f.cuantos) cout << f.menor;
        cout << '\n';
        if (!f.cuantos) break;
    }
}

int main(int argc, char** argv) {
    try {
        if (argc != 3 && argc != 5) throw invalid_argument("Uso: programa D bloques [parte total]");
        auto lee = [](string s, unsigned a, unsigned b) {
            if (s.empty() || s.find_first_not_of("0123456789") != string::npos
                    || stoull(s) > b || stoull(s) < a) throw invalid_argument("Parámetro");
            return unsigned(stoull(s));
        };
        unsigned partes = argc > 3 ? lee(argv[4], 1, 1024) : 1U;
        unsigned parte = argc > 3 ? lee(argv[3], 0, partes-1) : 0U;
        recorre(lee(argv[1], 25, 44), lee(argv[2], 1, 160), parte, partes);
        return cout.good() ? 0 : 1;
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
