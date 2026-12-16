// Contraste sobre los pendientes históricos. Se recorren todos los plazos
// y se guarda el mínimo visitante en cada nodo de bajada, no sólo en hojas.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Natural = std::uint64_t;
using Mapa = std::unordered_map<Natural, int>;
const int fuera = 255;
std::vector<unsigned char> previos;
Mapa exceso;

Natural avanzar(Natural a) {
    return (a+(a&1)*(2*a+1)) >> 1;
}

int previo(Natural a) {
    if (a < previos.size()) return previos[a];
    const auto z = exceso.find(a);
    return z == exceso.end() ? fuera : z->second;
}

template <bool insertar>
void extender(Natural a, int j, Mapa &local) {
    if constexpr (insertar) {
        if (previo(a) <= j) return;
        if (a < previos.size()) previos[a] = static_cast<unsigned char>(j);
        else exceso[a] = j;
    } else {
        if (!local.emplace(a, j).second) return;
    }
    if (a == 1) return;
    if (a%3 == 2) extender<insertar>((2*a-1)/3, j, local);
    if (!(a&1)) {
        extender<insertar>(a >> 1, j, local);
        return;
    }
    if ((a & 3) == 1) extender<insertar>((3*a+1)/4, j, local);
    Natural u = a+1;
    int signo = 1;
    while (!(u&1)) {
        u >>= 1;
        signo = 4-signo;
    }
    if ((u & 3) == Natural(signo)) extender<insertar>(a >> 1, j, local);
}

void cargar(Natural a, int J, Mapa &m) {
    for (int j = 0; j <= J; ++j) {
        extender<false>(a, j, m);
        a = avanzar(a);
    }
}

void agregar(Natural a, int J) {
    Mapa vacio;
    for (int j = 0; j <= J; ++j) {
        extender<true>(a, j, vacio);
        a = avanzar(a);
    }
}

int primero(const Mapa &m, int H, int modo) {
    int minimo = fuera;
    for (auto [a, i] : m) {
        int j = previo(a);
        if (modo == 1 && j <= H) minimo = std::min(minimo, i);
        if (modo == 2 && i <= H) minimo = std::min(minimo, j);
        if (!modo) minimo = std::min(minimo, std::max(i, j));
    }
    return minimo;
}

int fecha(int a, int b, int cruce) {
    if (a > b) std::swap(a, b);
    if (cruce <= a) return a;
    return std::min(b, cruce);
}

int main(int argc, char **argv) {
    if (argc != 5) throw std::invalid_argument("h H J tabla_anterior");
    int h = std::stoi(argv[1]), H = std::stoi(argv[2]), J = std::stoi(argv[3]);
    if (h < 1 || h > 21 || H < 0 || H > J || J > 40)
        throw std::invalid_argument("dominio");
    std::ifstream f(argv[4]);
    if (!f) throw std::runtime_error("falta la tabla");
    previos.resize(Natural(1) << (h+8), fuera);
    Natural k, l = 0;
    int p, q, d, r, s, u, v, c;
    while (f >> k >> p >> q >> d >> r >> s >> u >> v >> c) {
        if ((u != 4 && v != 4) || (c && (u != 4 || v != 4))) continue;
        if (k < l || k >= (Natural(2) << h)) throw std::runtime_error("índice");
        while (l < k) {
            agregar(9*l+2, J);
            agregar(81*l+20, J);
            ++l;
        }
        Mapa x, y;
        cargar(9*k+2, J, x);
        cargar(81*k+20, J, y);
        int cruce = fuera;
        for (auto [a, i] : x) {
            auto it = y.find(a);
            if (it != y.end()) cruce = std::min(cruce, std::max(i, it->second));
        }
        int a = primero(x, H, 0), b = primero(y, H, 0);
        if ((a > H) != (u == 4) || (b > H) != (v == 4) || (cruce <= H) != bool(c))
            throw std::runtime_error("discrepancia inicial");
        int o = fecha(primero(x, H, 1), primero(y, H, 1), cruce);
        int w = fecha(primero(x, H, 2), primero(y, H, 2), cruce <= H ? cruce : fuera);
        std::cout << k << " " << a << " " << b << " " << cruce << " " << o << " " << w << "\n";
    }
    if (!f.eof()) throw std::runtime_error("formato de fila");
}
