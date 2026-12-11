#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Entero = std::uint64_t;

struct Salto {
    Entero factor, imagen, seguro;
    unsigned impares;
};

struct Cobertura {
    Entero inferior, superior;
    unsigned profundidad, ancho;
    std::vector<Salto> tabla;
    Entero agrupados = 0, individuales = 0, clases = 0;
    unsigned maximo = 0;
    Entero testigo = 0;

    void anotar(unsigned cantidad, Entero n) {
        if (cantidad > maximo) {
            maximo = cantidad;
            testigo = n;
        }
    }

    void preparar() {
        const Entero modulo = Entero(1) << ancho;
        for (Entero r = 0; r < modulo; ++r) {
            Entero x = r, p = 1;
            unsigned o = 0;
            for (unsigned i = 0; i < ancho; ++i) {
                if (x & 1) { x = 3*x+1; p *= 3; ++o; }
                x /= 2;
            }
            tabla.push_back({p, x, (std::numeric_limits<Entero>::max()-x)/p, o});
        }
    }

    void cubrir(unsigned d, Entero r, Entero p, Entero imagen, unsigned o) {
        const Entero modulo = Entero(1) << d;
        const Entero bajo = inferior + ((r-inferior) & (modulo-1));
        if (bajo >= superior) return;
        const Entero primero = imagen + p*((bajo-r)/modulo);
        const Entero cantidad = 1 + (superior-1-bajo)/modulo;
        if (2*p <= modulo && primero <= bajo/2) {
            agrupados += cantidad;
            ++clases;
            anotar(o, bajo);
            return;
        }
        if (d < profundidad) {
            for (unsigned bit = 0; bit <= 1; ++bit) {
                Entero x = imagen + bit*p;
                const unsigned impar = x & 1;
                if (impar) x = 3*x+1;
                cubrir(d+1, r+modulo*bit, impar ? 3*p : p, x/2, o+impar);
            }
            return;
        }
        individuales += cantidad;
        Entero n = bajo, y = primero;
        for (Entero t = 0; t < cantidad; ++t, n += modulo, y += p) {
            Entero x = y;
            unsigned impares = o;
            unsigned pasos = d;
            while (x > n/2) {
                if (pasos >= 2048) throw std::runtime_error("horizonte agotado");
                const auto &s = tabla[x & (tabla.size()-1)];
                const Entero cociente = x >> ancho;
                if (cociente > s.seguro) throw std::overflow_error("salto fuera de uint64");
                x = s.factor*cociente + s.imagen;
                impares += s.impares;
                pasos += ancho;
            }
            anotar(impares, n);
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    const auto a = std::stoull(argv[1]), b = std::stoull(argv[2]);
    const auto d = std::stoul(argv[3]), w = std::stoul(argv[4]);
    // Dentro de estos límites la construcción de la tabla y el árbol son exactos en uint64.
    if (a == 0 || a >= b || b > (Entero(1)<<35) || d > 25 || w == 0 || w > 16) return 2;
    Cobertura datos{a,b,static_cast<unsigned>(d),static_cast<unsigned>(w),{}};
    datos.preparar();
    datos.cubrir(0,0,1,0,0);
    if (datos.agrupados + datos.individuales != b-a) return 1;
    std::cout << a << ' ' << b << ' ' << d << ' ' << w << ' ' << datos.clases << ' '
              << datos.agrupados << ' ' << datos.individuales << ' ' << datos.maximo
              << ' ' << datos.testigo << '\n';
}
