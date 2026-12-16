// Plazo mínimo de apoyo y cruce. Sólo se guardan terminales y su primera fecha.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Entero = std::uint64_t;
using Byte = std::uint8_t;
constexpr int infinito = 255;

Entero t(Entero a) {
    return a%2 ? (3*a+1)/2 : a/2;
}

bool posible(Entero a) {
    while (a%16 == 3) a = 6*(a/16)+1;
    return a%16 == 11 || a%32 == 23;
}

bool inferior(Entero a) {
    int r = __builtin_ctzll(a+1);
    return (((a+1) >> r) & 3) == (r%2 ? 3 : 1);
}

struct Registro {
    std::vector<Byte> menores;
    std::unordered_map<Entero, Byte> mayores;
    explicit Registro(int h) : menores(Entero(1) << (h+7), infinito) {}
    int consultar(Entero a) const {
        if (a < menores.size()) return menores[a];
        auto it = mayores.find(a);
        return it == mayores.end() ? infinito : it->second;
    }
    void guardar(Entero a, Byte i) {
        if (a < menores.size()) menores[a] = std::min(menores[a], i);
        else {
            auto [it, nueva] = mayores.try_emplace(a, i);
            if (!nueva) it->second = std::min(it->second, i);
        }
    }
};

struct Hojas {
    std::vector<std::pair<Entero, Byte>> lista;
    Entero raices = 0;
    Entero entradas = 0;
    void bajar(Entero a, Byte i) {
        bool hecho = false;
        if (a > 1 && (a%2 == 0 || inferior(a))) {
            hecho = true;
            bajar(a/2, i);
        }
        if (a > 1 && a%4 == 1) {
            hecho = true;
            bajar((3*a+1)/4, i);
        }
        if (a%3 == 2) {
            hecho = true;
            bajar((2*a-1)/3, i);
        }
        if (!hecho) {
            for (auto [b, j] : lista) if (a == b) return;
            lista.emplace_back(a, i);
        }
    }
    void cargar(Entero a, int J, bool filtrar) {
        lista.clear();
        bajar(a, 0);
        ++raices;
        for (int i = 1; i <= J; ++i) {
            bool abrir = !filtrar || posible(a);
            a = t(a);
            if (abrir) {
                bajar(a, static_cast<Byte>(i));
                ++raices;
            }
        }
        entradas += lista.size();
    }
    void publicar(Registro &registro) const {
        for (auto [a, i] : lista) registro.guardar(a, i);
    }
};

struct Reloj {
    int igual = infinito;
    int origen = infinito;
    int visitante = infinito;
    void anotar(int i, int j, int H) {
        igual = std::min(igual, std::max(i, j));
        if (j <= H) origen = std::min(origen, i);
        if (i <= H) visitante = std::min(visitante, j);
    }
};

Reloj apoyo(const Hojas &lado, const Registro &registro, int H) {
    Reloj r;
    for (auto [a, i] : lado.lista) r.anotar(i, registro.consultar(a), H);
    return r;
}

Reloj cruce(const Hojas &x, const Hojas &y, int H) {
    Reloj r;
    for (auto [a, i] : x.lista)
        for (auto [b, j] : y.lista)
            if (a == b) r.anotar(i, j, H);
    return r;
}

int cubre(int x, int y, int c) {
    return std::min(std::max(x, y), std::max(std::min(x, y), c));
}

int main(int argc, char **argv) {
    if (argc != 5) throw std::invalid_argument("h H J filtrar");
    int h = std::stoi(argv[1]), H = std::stoi(argv[2]), J = std::stoi(argv[3]);
    bool filtro = std::stoi(argv[4]) != 0;
    // Para estos límites, incluso (3/2)^J*(81*2^(h+1)+21) < 2^56.
    if (h < 1 || h > 21 || H < 0 || H > J || J > 40)
        throw std::invalid_argument("fuera del dominio");
    const Entero N = Entero(1) << h;
    Registro registro(h);
    Hojas x, y;
    for (Entero k = 0; k < 2*N; ++k) {
        x.cargar(9*k+2, J, filtro);
        y.cargar(81*k+20, J, filtro);
        if (k >= N) {
            auto a = apoyo(x, registro, H);
            auto b = apoyo(y, registro, H);
            auto c = cruce(x, y, H);
            if (cubre(a.igual, b.igual, c.igual) > H) {
                // Al ampliar el objetivo, ambos extremos actuales amplían también el cruce.
                // Al ampliar sólo el visitante anterior, el cruce conserva su plazo H.
                int o = cubre(a.origen, b.origen, c.igual);
                int v = cubre(a.visitante, b.visitante, c.igual <= H ? c.igual : infinito);
                std::cout << k << " " << a.igual << " " << b.igual << " " << c.igual
                          << " " << o << " " << v << "\n";
            }
        }
        x.publicar(registro);
        y.publicar(registro);
    }
    std::cerr << "Inicios " << 4*N << " puntos " << 4*N*(J+1)
              << " evaluados " << x.raices+y.raices
              << " terminales " << x.entradas+y.entradas << "\n";
}
