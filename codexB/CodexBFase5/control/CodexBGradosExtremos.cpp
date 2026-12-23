// R132. Cota exterior de la ramificación en los 6800 padres.
// Los tritos se leen de menor a mayor potencia. Ninguna tabla de
// residuos incompleta se utiliza para aceptar una trayectoria.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint32_t;
using L = std::uint64_t;
using H = __uint128_t;
using B = std::uint8_t;
constexpr U M = 589824, N = 43046721, K = N / 3, L13 = 1594323;  // 3^16, 3^15, 3^13
struct Base { U r, z, modulo, peso, entradas; };
std::vector<Base> bases;
std::array<std::vector<U>, L13> indice;
std::vector<B> plazo(N, 255);
std::vector<B> techo[45];
std::array<L, 46> visitas{}, altos{}, eliminados{}, quedan{};

void exige(bool b) {
    if (!b) throw std::runtime_error("Falló una condición del recuento de entradas");
}

void fuente(const char* ruta) {
    std::ifstream f(ruta);
    std::vector<bool> vistos(M);
    std::string linea;
    while (std::getline(f, linea)) {
        std::istringstream s(linea);
        U r;
        exige(bool(s >> r) && r < M && r % 4 == 3 && r % 3 != 2 && !vistos[r]);
        vistos[r] = true;
        U z = r, m = 9, p = 0, g = (r % 3 != 0);
        for (U j = 1; j <= 16; ++j) {
            if (z % 2) { z = 3*z+1; m *= 3; ++p; }
            z /= 2;
            g += (j == 1 || z % 9 == 2 || z % 9 == 8);
        }
        exige(11 <= p && p <= 16 && z % 3 && z < m && m % L13 == 0);
        indice[z % L13].push_back(bases.size());
        bases.push_back({r,z,m,p,g});
    }
    exige(bases.size() == 6800);
}

U mitad(U z) { return (z + (z % 2)*N) / 2; }

// Toda unidad con plazo t tiene una llegada de W en fecha <=t.
// El paso impar usa tres levantamientos de un residuo de 15 tritos.
void cubre() {
    std::vector<B> cuenta(K);
    std::vector<U> f,g;
    for (auto a : bases) if (a.modulo <= N) {
        for (U z = a.z; z < N; z += a.modulo) {
            exige(plazo[z] == 255);
            plazo[z] = 16;
            f.push_back(z);
        }
    }
    for (U j = 17; j <= 44; ++j) {
        auto incluye = [&](U v) {
            if (plazo[v] == 255) { plazo[v] = j; g.push_back(v); }
        };
        for (auto z : f) {
            incluye(mitad(z));
            U x = z % K;
            if (++cuenta[x] == 3) incluye(mitad(3*x+1));
        }
        f.swap(g);
        g.clear();
    }
}

// Mayor número de entradas adicionales sin pasar por un sitio
// que ya tenga una llegada de fecha estrictamente anterior.
void cotas() {
    for (U i = 44; i >= 16; --i) {
        techo[i].resize(N);
        if (i == 44) continue;
        auto rama = [i](U y) {
            return plazo[y] > i ? techo[i+1][y]+(y%9 == 2 || y%9 == 8) : 0;
        };
        for (U z = 1; z < N; ++z) if (z % 3 && plazo[z] >= i)
            techo[i][z] = std::max(rama(mitad(z)), rama(mitad(3*(z%K)+1)));
    }
}

// Se prueba si existe UNA ruta más corta para el cilindro entero
// z mod a, con fecha >=16. No encontrarla sólo deja un candidato.
bool anterior(H z, H a, int j) {
    if (j < 16 || z%3 == 0 || a < L13) return false;
    for (U t : indice[z%L13]) {
        const auto& v = bases[t];
        if (v.modulo <= a && z % v.modulo == v.z) return true;
    }
    if (j == 16) return false;
    if (anterior(2*z, a, j-1)) return true;
    return z%3 == 2 && anterior((2*z-1)/3, a/3, j-1);
}

// T^i(P_r(t+s*n)) = z+a*n, a potencia de tres >=N.
// Se conservan todos los índices del padre, incluido n=0. En el
// recorrido p<=44, a<=3^49 y z<a. Aun al retroceder 28 fechas
// los valores están bajo 2^28*3^49 < 2^128.
void recorre(U r, U i, U g, U p, L t, L s, H z, H a) {
    ++visitas[i];
    U x = z % N;
    exige(i <= 44 && g <= i+1 && z < a && a % N == 0 && t < s && x % 3);
    if (g >= 35) {
        ++altos[i];
        if (anterior(z, a, i-1)) { ++eliminados[i]; return; }
        ++quedan[i];
        std::cout << r << ',' << i << ',' << g << ',' << t << ','
                  << s << ',' << p << '\n';
    }
    if (i == 44 || g + techo[i][x] < 35) return;
    for (U bit = 0; bit <= 1; ++bit) {
        L b = (z%2 != bit);
        H v = z + a*b;
        H y = (bit ? 3*v+1 : v)/2;
        if (plazo[y%N] <= i) continue;
        recorre(r, i+1, g+(y%9 == 2 || y%9 == 8), p+bit,
                t+s*b, 2*s, y, bit ? 3*a : a);
    }
}
}

int main(int argc, char** argv) {
    exige(argc == 2);
    fuente(argv[1]);
    cubre();
    cotas();
    std::cout << "r,i,g,t,s,p\n";
    for (auto a : bases) {
        U s = std::max(1U, N/a.modulo);
        for (U t = 0; t < s; ++t)
            recorre(a.r,16,a.entradas,a.peso,t,s,a.z+H(a.modulo)*t,std::max(a.modulo,N));
    }
    for (U i = 16; i <= 44; ++i) {
        exige(altos[i] == eliminados[i]+quedan[i]);
        std::cerr << i << ' ' << visitas[i] << ' ' << altos[i] << ' '
                  << eliminados[i] << ' ' << quedan[i] << '\n';
    }
}
