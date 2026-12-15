// Censo exacto de continuaciones en pie. Una fila por padre, corte y peso.
// Compilar sin NDEBUG para comprobar los límites enteros.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>

using Entero = std::uint64_t;
constexpr int MAXIMO = 33;
constexpr Entero LIMITE = std::numeric_limits<Entero>::max();
Entero tres[MAXIMO + 3];
int tope;

struct Cuenta {
    Entero vivas, antes, total, primeras, colas;
};

Cuenta cuenta[MAXIMO+1][MAXIMO+1];

bool visita(Entero n, Entero y, int e, int disponibles, bool &cola) {
    // disponibles = h+3-j. Si se elimina un impar, e y disponibles
    // disminuyen juntos. Una duplicación sólo disminuye disponibles.
    if (e > disponibles) return false;
    const Entero cupo = (Entero(9) << disponibles) >> 3;
    if (tres[e] <= cupo) {
        if (y < n) return true;
        if (disponibles < 3 || tres[e] < cupo) cola = true;
    }
    if (!e || !disponibles || y%3 == 0) return false;
    assert(y <= LIMITE/2);
    if (y%3 == 2 && visita(n, (2*y-1)/3, e-1, disponibles-1, cola)) return true;
    return visita(n, 2*y, e, disponibles-1, cola);
}

void seguir(Entero n, Entero y, int h, int w, int fecha) {
    if (tres[w] < (Entero(1) << h)) return;
    auto &c = cuenta[h][w];
    ++c.vivas;
    if (!fecha) {
        bool cola = false;
        if (visita(n, y, w+2, h+3, cola)) {
            ++c.primeras;
            fecha = h;
        } else if (cola) {
            ++c.colas;
        }
    }
    if (fecha) {
        ++c.total;
        if (fecha <= 25) ++c.antes;
    }
    if (h == tope) return;
    for (Entero i : {0, 1}) {
        Entero x = y+i*tres[w+2];
        assert(y <= x && x < LIMITE/3);
        seguir(n+i*(Entero(9) << h), x%2 ? (3*x+1)/2 : x/2, h+1, w+x%2, fecha);
    }
}

int main(int argc, char **argv) {
    assert(argc == 2);
    tope = std::atoi(argv[1]);
    assert(25 <= tope && tope <= MAXIMO);
    tres[0] = 1;
    for (int i=1; i<=MAXIMO+2; ++i) tres[i]=3*tres[i-1];
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int padres = 0;
    Entero r;
    while (std::cin >> r) {
        assert(0<r && r<589824);
        Entero y = r;
        int w = 0;
        for (int i=0; i<16; ++i) {
            w += y%2;
            y = y%2 ? (3*y+1)/2 : y/2;
            assert(tres[w] >= (Entero(1) << (i+1)));
        }
        seguir(r,y,16,w,0);
        for (int h=16; h<=tope; ++h) {
            for (int u=w; u<=h; ++u) {
                auto &c = cuenta[h][u];
                if (c.vivas)
                    std::cout << r << ' ' << h << ' ' << u << ' ' << c.vivas << ' '
                              << c.antes << ' ' << c.total << ' ' << c.primeras << ' '
                              << c.colas << '\n';
                c={};
            }
        }
        if (++padres % 500 == 0) std::cerr << padres << '\n';
    }
    assert(padres == 6800);
}
