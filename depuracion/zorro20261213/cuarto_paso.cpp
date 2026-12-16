// Árbol numérico independiente de la criba por progresiones.
// Para un k con entrada se emite también la primera fecha alcanzada en y.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Valor = __uint128_t;
constexpr int plazo = 24;

Valor paso(Valor n) {
    return n % 2 ? (3*n+1)/2 : n/2;
}

struct Entrada {
    int j;
    Valor sitio;
};

struct Prefijo {
    Valor x, y;
    std::vector<Entrada> llegadas;
    bool admite(Valor a) const {
        return (a <= x && a % 9 == 2) || (a < y && a % 81 == 20);
    }
    bool hay(Valor a, int j) const {
        if (a % 3 == 0) return false;
        if (admite(a)) return true;
        if (j == plazo) return false;
        return (a % 3 == 2 && hay((2*a-1)/3,j+1)) || hay(2*a,j+1);
    }
    void buscar(Valor a, int j) {
        if (a % 3 == 0) return;
        if (admite(a)) llegadas.push_back({j,a});
        if (j == plazo) return;
        if (a % 3 == 2) buscar((2*a-1)/3,j+1);
        buscar(2*a,j+1);
    }
};

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "20" && std::string(argv[1]) != "21")) {
        std::cerr << "Uso: cuarto_paso 20|21\n";
        return 1;
    }
    const Valor inicio = Valor(1) << std::stoi(argv[1]);
    for (Valor k = inicio; k < 2*inicio; ++k) {
        Prefijo p{9*k+2,81*k+20,{}};
        int s = 0;
        Valor z = p.y;
        while (z % 2) {
            z = paso(z);
            ++s;
        }
        if (s+4 > plazo) continue;
        Valor anterior = paso(paso(paso(z))), fin = paso(anterior);
        if (fin % 3 != 2) continue;
        if (p.admite(fin)) {
            p.llegadas.push_back({0,fin});
        }
        {
            // Todas las entradas con predecesor distinto, aun si ya se visitó otro sitio.
            if (2*fin != anterior) p.buscar(2*fin,1);
            if (fin % 3 == 2 && (2*fin-1)/3 != anterior) p.buscar((2*fin-1)/3,1);
        }
        if (p.llegadas.empty()) continue;
        int i = 0;
        for (Valor a = p.y; i < s+4 && !p.hay(a,0); a = paso(a)) ++i;
        std::sort(p.llegadas.begin(),p.llegadas.end(),[](Entrada a, Entrada b) {
            return a.j != b.j ? a.j < b.j : a.sitio < b.sitio;
        });
        for (const auto &e : p.llegadas) {
            std::cout << std::uint64_t(k) << ' ' << s << ' ' << int((z+1)%16) << ' ' << e.j << ' '
                      << std::uint64_t(e.sitio) << ' ' << i << '\n';
        }
    }
}
