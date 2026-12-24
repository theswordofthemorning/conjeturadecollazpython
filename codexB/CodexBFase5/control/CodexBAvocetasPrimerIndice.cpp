// Codex B, Avocetas R1378–1386. Atajo T, fecha cero incluida.
// Calcula el árbol en 1..M por fechas ascendentes. Se añade K/3
// (parte entera) al límite para comparar todos los rivales necesarios.
// C++17. Uso: programa M K [densidad]. Salida CSV. Todos los argumentos
// son enteros, densidad fija cuánto reservar en el vector de destinos.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;

struct Camino {
    u64 y;
    u32 n, w;
};

static u32 leer(const char* p, u32 a, u32 b) {
    string s(p);
    if (s.empty() || s.find_first_not_of("0123456789") != string::npos)
        throw invalid_argument("Se esperaba un entero natural");
    auto x = stoull(s);
    if (x < a || x > b) throw invalid_argument("Parámetro fuera de rango");
    return static_cast<u32>(x);
}

static vector<u32> umbrales(u32 K) {
    vector<u32> tabla(K + 1, 0);
    // Potencia de tres en base 2^32. Al pasar de 2^(d-1) a
    // 2^d basta una multiplicación por tres, si se queda corta.
    vector<u32> tres(K / 32 + 2, 0);
    tres[0] = 1;
    for (u32 d = 1; d <= K; ++d) {
        tabla[d] = tabla[d - 1];
        if (tres[d / 32] < (1U << (d % 32))) {
            u64 resto = 0;
            for (auto& cifra : tres) {
                u64 t = 3ULL * cifra + resto;
                cifra = static_cast<u32>(t);
                resto = t >> 32;
            }
            if (resto) throw overflow_error("Umbral fuera de rango");
            ++tabla[d];
        }
    }
    return tabla;
}

static u64 paso(u64 x) {
    if (!(x & 1)) return x / 2;
    if (x > (numeric_limits<u64>::max() - 1) / 3)
        throw overflow_error("Desbordamiento en el paso impar");
    return (3 * x + 1) / 2;
}

class Llegadas {
    vector<u32> cercanas;
    unordered_map<u64, u32> lejanas;
public:
    explicit Llegadas(size_t largo) : cercanas(largo + 1, 0) {}
    u32& operator[](u64 y) {
        return y < cercanas.size() ? cercanas[y] : lejanas[y];
    }
    size_t fuera() const { return lejanas.size(); }
};

static int calcula(u32 M, u32 K, u32 densidad) {
    const u32 B = M + K / 3;
    const auto tabla = umbrales(K);
    Llegadas mejores(size_t(B) * densidad);
    vector<Camino> vivos;
    vivos.reserve((B + 1) / 2);
    // En la primera fecha todo par pierde contra su mitad y cada
    // impar gana. Los impares distintos tienen imágenes distintas.
    for (u32 n = 1; n <= B; n += 2)
        vivos.push_back({n, n, 0});
    cout << "d,cantidad,minimo,salida,peso,suma_indices,xor_indices"
            ",fecha_rival,peso_rival\n";
    u64 maximo = 0;
    for (u32 d = 1; d <= K; ++d) {
        const u64 meta = paso(vivos.front().y);
        const u32 antes = vivos.front().n;
        size_t puestos = 0;
        for (auto v : vivos) {
            v.w += v.y & 1;
            v.y = paso(v.y);
            maximo = max(maximo, v.y);
            u32& anterior = mejores[v.y];
            // Cero codifica la oferta inicial desde y cuando y <= B.
            // Para y > B indica que aún no hubo ofertas.
            if (anterior || v.y <= B) {
                u32 k = anterior >> 16, u = anterior & 65535U;
                if (v.w < u + tabla[d - k]) continue;
                if (d == k && v.w == u) continue;  // orden creciente
            }
            anterior = (d << 16) | v.w;
            vivos[puestos++] = v;
        }
        vivos.resize(puestos);
        puestos = 0;
        u64 suma = 0;
        u32 mezcla = 0, cantidad = 0;
        for (auto v : vivos) {
            if (mejores[v.y] != ((d << 16) | v.w)) continue;
            vivos[puestos++] = v;
            if (v.n <= M) {
                ++cantidad;
                suma += v.n;
                mezcla ^= v.n;
            }
        }
        vivos.resize(puestos);
        cout << d << ',' << cantidad << ',';
        if (cantidad) {
            const auto& a = vivos.front();
            cout << a.n << ',' << a.y << ',' << a.w;
        } else {
            cout << ",,";
        }
        cout << ',' << suma << ',' << mezcla << ',';
        if (!cantidad || vivos.front().n != antes) {
            u32 marca = mejores[meta];
            cout << (marca >> 16) << ',' << (marca & 65535U);
        } else {
            cout << ',';
        }
        cout << '\n';
        if (!cantidad) break;
    }
    cerr << "Límite " << M << " margen " << B - M << " mayor salida examinada "
         << maximo << " destinos en tabla dispersa " << mejores.fuera() << '\n';
    return cout.good() ? 0 : 1;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3 && argc != 4) throw invalid_argument("Uso: programa M K [densidad]");
        return calcula(leer(argv[1], 1, 1U << 26), leer(argv[2], 1, 4096),
                       argc == 4 ? leer(argv[3], 0, 8) : 4);
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
