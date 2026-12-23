// Weighted distribution of maximum inverse gain at heights H-1 and H.
// C++17. Integers fit in 64 bits for 1 <= H <= 30. No external dependencies.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
constexpr int max_h = 30;
using Matriz = std::array<std::array<u64, max_h + 1>, max_h + 1>;

struct Palabra {
    int r, j;
};

struct Capa {
    u64 fin;
    Palabra previa, actual;
};

struct Arbol {
    int h;
    std::array<u64, max_h + 1> tres{};
    std::vector<u64> clases;
    Matriz anterior{}, total{};

    explicit Arbol(int altura): h(altura) {
        tres[0] = 1;
        for (int r = 1; r <= h; ++r) tres[r] = 3 * tres[r-1];
    }

    // Compare gains after cancelling common powers of 2 and 3.
    Palabra mayor(Palabra a, Palabra b) const {
        if (a.r <= b.r && a.j >= b.j) return b;
        if (a.r >= b.r && a.j <= b.j) return a;
        if (a.r > b.r) return tres[a.r-b.r] > (u64(1) << (a.j-b.j)) ? a : b;
        return tres[b.r-a.r] > (u64(1) << (b.j-a.j)) ? b : a;
    }

    u64 contar() const {
        Matriz n{};
        n[0][0] = 1;
        u64 suma = 1;
        for (int j = 1; j <= h; ++j) {
            for (int r = 1; r <= j; ++r) {
                if (tres[r] <= (u64(1) << j)) continue;
                n[r][j] = n[r-1][j-1] + n[r][j-1];
                suma += n[r][j];
            }
        }
        return suma;
    }

    // Prepend a bit at the root end. Retain words whose nonempty
    // suffixes all have gain greater than one.
    void generar(int r, int j, u64 y) {
        u64 izquierda = 0;
        for (u64 n = y, i = 1; i <= u64(r); ++i, n /= 3)
            izquierda += (n % 3) * tres[h-i];
        clases.push_back((izquierda << 10) | (u64(r) << 5) | u64(j));
        if (j == h) return;
        for (int e = 0; e <= 1; ++e) {
            const u64 m = tres[r+e];
            if (m <= (u64(1) << (j+1))) continue;
            u64 z = e ? 3*y+1 : y;
            if (z % 2) z += m;
            generar(r+e, j+1, z/2);
        }
    }

    // In reversed ternary digit order, a class is a contiguous interval.
    // At any point the active intervals form a nested stack.
    void barrer() {
        std::sort(clases.begin(), clases.end());
        std::vector<Capa> pila;
        u64 x = 0;
        auto avanzar = [&](u64 meta) {
            while (!pila.empty()) {
                const Capa& c = pila.back();
                const u64 y = std::min(meta, c.fin);
                if (y < x) throw std::logic_error("backwards interval");
                anterior[c.previa.r][c.previa.j] += y-x;
                total[c.actual.r][c.actual.j] += y-x;
                x = y;
                if (x < c.fin) break;
                pila.pop_back();
            }
            if (x != meta) throw std::logic_error("uncovered interval");
        };
        for (u64 clave: clases) {
            const u64 inicio = clave >> 10;
            Palabra w{int((clave >> 5) & 31), int(clave & 31)};
            avanzar(inicio);
            Capa c{inicio + tres[h-w.r], {0,0}, {0,0}};
            if (!pila.empty()) {
                if (pila.back().fin < c.fin) throw std::logic_error("crossing");
                c.previa = pila.back().previa;
                c.actual = pila.back().actual;
            }
            if (w.j < h) c.previa = mayor(c.previa,w);
            c.actual = mayor(c.actual,w);
            if (!pila.empty() && pila.back().fin == c.fin) pila.back() = c;
            else pila.push_back(c);
        }
        avanzar(tres[h]);
        if (!pila.empty()) throw std::logic_error("unfinished");
    }

    void imprimir(const Matriz& a, int limite) const {
        u64 masa = 0;
        for (int r = 0; r <= h; ++r) {
            for (int j = 0; j <= h; ++j) {
                const u64 n = a[r][j];
                if (!n) continue;
                masa += n;
                std::cout << h << ',' << limite << ',' << r << ',' << j << ',' << n << '\n';
            }
        }
        if (masa != tres[h]) throw std::logic_error("mass");
    }

    void ejecutar() {
        const u64 cantidad = contar();
        clases.reserve(cantidad);
        generar(0,0,0);
        if (clases.size() != cantidad) throw std::logic_error("word count");
        barrer();
        std::cerr << "H=" << h << " words=" << cantidad << '\n';
        imprimir(anterior,h-1);
        imprimir(total,h);
    }
};

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    std::cout << "depth,horizon,ones,length,cells\n";
    for (int i = 1; i < argc; ++i) {
        int h = std::stoi(argv[i]);
        if (h < 1 || h > max_h) throw std::invalid_argument("expect 1 <= H <= 30");
        Arbol(h).ejecutar();
    }
}
