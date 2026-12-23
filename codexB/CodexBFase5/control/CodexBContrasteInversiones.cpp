// Codex B · Contraste independiente de las inversiones en un enlace.
// C++17. Sólo lee la lista de los padres. Retroceso literal de T, incluso
// en múltiplos de 3 y sin atajo de 16. Compara por multiplicación exacta.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#include <algorithm>
#include <stdexcept>

using N = std::uint64_t;
using G = __uint128_t;
using Fila = std::array<N, 9>;
constexpr unsigned P = 589824;
constexpr unsigned K = 45;

std::array<bool, P> padres{};
std::array<G, K+1> tres{};
N visitados = 0, viajeros = 0;
struct Punto { N origen, fecha, peso, anterior; };

void exige(bool ocurre) {
    if (!ocurre) throw std::runtime_error("Comprobación fallida");
}

void entra(N x, unsigned j, unsigned w, N previo, std::vector<Punto>& lista) {
    ++visitados;
    if (padres[x%P]) {
        lista.push_back({x, j, w, previo});
        ++viajeros;
    }
    if (j == K) return;
    exige(x > 0 && x <= (std::numeric_limits<N>::max() >> 1));
    entra(x+x, j+1, w, (j == 0 ? x+x : previo), lista);
    if ((x+x-1)%3 == 0) {
        N y = (x+x-1)/3;
        exige((y&1) && (3*y+1)/2 == x);
        entra(y, j+1, w+1, (j == 0 ? y : previo), lista);
    }
}

int main(int argc, char** argv) {
    exige(argc == 2);
    std::ifstream fuente(argv[1]);
    std::string linea;
    unsigned n = 0;
    while (std::getline(fuente, linea)) {
        std::istringstream in(linea);
        N r;
        exige(bool(in >> r) && r < P && r%4 == 3 && !padres[r]);
        padres[r] = true;
        ++n;
    }
    exige(n == 6800);
    tres[0] = 1;
    for (unsigned i = 1; i <= K; ++i) tres[i] = 3*tres[i-1];
    exige(tres[K] < ((G(1)<<127)>>K));

    // Todas las salidas posibles del impar pequeño en 1 a 45 pasos.
    std::set<N> metas;
    for (N m = 1; m < 640; m += 2) {
        N z = m;
        for (unsigned i = 1; i <= K; ++i) {
            z = (z&1) ? (3*z+1)/2 : z/2;
            metas.insert(z);
        }
    }
    std::vector<Fila> filas;
    for (N z : metas) {
        std::vector<Punto> lista;
        entra(z,0,0,0,lista);
        for (auto a : lista) for (auto b : lista) {
            if (a.origen > b.origen) continue;
            if (a.fecha && b.fecha && a.anterior == b.anterior) continue;
            if ((tres[b.peso]<<a.fecha) <= (tres[a.peso]<<b.fecha)) continue;
            filas.push_back({a.origen,b.origen,a.fecha,b.fecha,a.peso,b.peso,
                             a.anterior,b.anterior,z});
        }
    }
    std::sort(filas.begin(),filas.end());
    std::cout << "a,b,i,j,p,q,previo_a,previo_b,z\n";
    for (const auto& f : filas) {
        for (unsigned i = 0; i < f.size(); ++i)
            std::cout << (i ? "," : "") << f[i];
        std::cout << "\n";
    }
    std::cerr << "Destinos " << metas.size() << ", nodos " << visitados
              << ", viajeros con fecha " << viajeros
              << ", inversiones " << filas.size() << "\n";
}
