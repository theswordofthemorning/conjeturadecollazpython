// Comparación por índice. Se consulta antes de insertar los dos lados de k.
// Parámetros h H archivo. Intervalo 2^h <= k < 2^(h+1), fechas de 0 a H.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <unordered_set>
#include <vector>

using N = std::uint64_t;

int parametro(std::string_view texto, int limite) {
    int n;
    auto fin = texto.data() + texto.size();
    auto r = std::from_chars(texto.data(), fin, n);
    if (r.ec != std::errc{} || r.ptr != fin || n < 0 || n > limite)
        throw std::invalid_argument("parámetro fuera de rango");
    return n;
}

N paso(N a) {
    if (a > (std::numeric_limits<N>::max() - 1) / 3)
        throw std::overflow_error("3a+1");
    return a % 2 ? (3*a+1)/2 : a/2;
}

int resto(N a) {
    int p = 1;
    N b = a+1;
    while (b % 2 == 0) {
        b /= 2;
        p = 4-p;
    }
    return int((b%4)*p%4);
}

struct Conjunto {
    std::vector<bool> bajo;
    std::unordered_set<N> alto;
    explicit Conjunto(N n) : bajo(512*n) {}
    bool tiene(N a) const { return a < bajo.size() ? bajo[a] : alto.count(a); }
    void agregar(N a) {
        if (a < bajo.size()) bajo[a] = true;
        else alto.insert(a);
    }
};

bool toca(const std::vector<N>& a, const std::vector<N>& b) {
    for (N z : a)
        if (std::find(b.begin(), b.end(), z) != b.end()) return true;
    return false;
}

struct Rutas {
    std::vector<N> prefijo, cadena, huella;

    void visitar(N a) {
        if (std::find(cadena.begin(), cadena.end(), a) != cadena.end()) return;
        cadena.push_back(a);
        if (a%2 == 1) huella.push_back(paso(a));
        int f = resto(a);
        if (f == 3) huella.push_back(2*a+1);
        if (a == 1) return;
        if (a%2 == 0 || f == 1) visitar(a/2);
        if (a%4 == 1) visitar((3*a+1)/4);
        if (a%3 == 2) visitar((2*a-1)/3);
    }

    void construir(N z, int H) {
        prefijo.clear();
        cadena.clear();
        huella.clear();
        for (int i=0; i<=H; ++i) {
            prefijo.push_back(z);
            N siguiente = paso(z);  // verifica también 2*z+1 para toda la cadena
            visitar(z);
            z = siguiente;
        }
        huella.insert(huella.end(), cadena.begin(), cadena.end());
    }

    void insertar(Conjunto& p, Conjunto& u) const {
        for (N z : prefijo) p.agregar(z);
        for (N z : huella) u.agregar(z);
    }

    bool apoyo(N x, const Conjunto& p) const {
        for (N z : prefijo)
            if (z < x/12 || p.tiene(z)) return true;
        return false;
    }

    int grado(N x, N y, const Conjunto& p, const Conjunto& u) const {
        int grado = 4;
        for (N a : huella) {
            if ((a%9 == 2 && a<x) || (a%81 == 20 && a<y)) return 1;
            if (p.tiene(a)) grado = 2;
            if (grado > 2 && u.tiene(a)) grado = 3;
        }
        return grado;
    }

    bool corte(N x) const {
        return *std::min_element(prefijo.begin(), prefijo.end()) < x/2;
    }
};

int main(int argc, char** argv) try {
    if (argc != 4) throw std::invalid_argument("uso: huellas h[0..21] H[0..34] salida");
    const N n = N(1) << parametro(argv[1], 21);
    const int H = parametro(argv[2], 34);
    std::ofstream salida(argv[3]);
    salida.exceptions(std::ios::failbit | std::ios::badbit);
    Conjunto prefijo(n), union_huellas(n);
    Rutas izq, der;
    for (N k=0; k<2*n; ++k) {
        N x = 9*k+2, y = 81*k+20;
        izq.construir(x, H);
        der.construir(y, H);
        if (k >= n) {
            bool a = izq.apoyo(x, prefijo), b = der.apoyo(x, prefijo);
            if (!(a && b)) {
                bool directa = toca(izq.prefijo, der.prefijo);
                if (!directa || !(a || b)) {
                    int u = a ? 0 : izq.grado(x, y, prefijo, union_huellas);
                    int v = b ? 0 : der.grado(x, y, prefijo, union_huellas);
                    bool cruce = toca(izq.huella, der.huella);
                    bool cx = !a && izq.corte(x), cy = !b && der.corte(x);
                    if ((cx && u != 1) || (cy && v != 1) || (directa && !cruce))
                        throw std::logic_error("inclusión incumplida");
                    salida << k << ' ' << !a << ' ' << !b << ' ' << directa << ' '
                           << cx << ' ' << cy << ' ' << u << ' ' << v << ' ' << cruce << '\n';
                }
            }
        }
        izq.insertar(prefijo, union_huellas);
        der.insertar(prefijo, union_huellas);
    }
    salida.close();
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
