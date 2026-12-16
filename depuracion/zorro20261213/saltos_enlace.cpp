// Saltos afines por hasta 12 paridades. El parámetro "primeras" detiene
// la rama en el primer inicio menor, aunque no esté en la franja.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>

using N = std::uint64_t;
struct Rama { N pendiente, suma; };
std::array<std::array<Rama,4096>,13> tabla;
constexpr std::array<unsigned,17> fechas = {29,32,35,37,40,43,46,48,51,54,59,62,65,70,73,81,92};

unsigned altura(std::string_view texto) {
    unsigned h;
    auto fin = texto.data()+texto.size();
    auto r = std::from_chars(texto.data(), fin, h);
    if (r.ec != std::errc{} || r.ptr != fin || h < 1 || h > 26)
        throw std::invalid_argument("altura fuera de rango");
    return h;
}

void iniciar() {
    for (unsigned i=1; i<=12; ++i) {
        for (unsigned r=0; r<(1u<<i); ++r) {
            N b=r, p=1;
            for (unsigned j=0; j<i; ++j) {
                if (b%2) {
                    p *= 3;
                    b = (3*b+1)/2;
                } else b /= 2;
            }
            tabla[i][r] = {p,b};
        }
    }
}

N mover(N a, unsigned j) {
    if (j>12 || !j) throw std::logic_error("longitud de salto");
    const auto& e = tabla[j][a&((1u<<j)-1)];
    N b = a>>j;
    if (b > (std::numeric_limits<N>::max()-e.suma)/e.pendiente)
        throw std::overflow_error("salto");
    return b*e.pendiente+e.suma;
}

struct Franja {
    N n;
    unsigned minimo;
    bool primeras;
    N enlaces = 0;

    unsigned visitar(N k, int tipo, unsigned profundidad) {
        if (profundidad >= 32) throw std::logic_error("se requiere más profundidad");
        N z = tipo ? 81*k+20 : 9*k+2;
        unsigned largo = 0;
        if (primeras) {
            for (unsigned j=1; j<=fechas.back(); ++j) {
                if (z > (std::numeric_limits<N>::max()-1)/3) throw std::overflow_error("paso");
                z = z%2 ? (3*z+1)/2 : z/2;
                if (z%9 != 2) continue;
                bool y = z%81 == 20 && z < 81*k+20;
                if (!y && z >= 9*k+2) continue;
                N m = y ? (z-20)/81 : (z-2)/9;
                if (m<n || j<minimo || !std::binary_search(fechas.begin(), fechas.end(), j)) return 0;
                if (!profundidad) ++enlaces;
                return 1+visitar(m, y, profundidad+1);
            }
            return 0;
        }
        z = mover(mover(z,10),10);
        unsigned previa = 20;
        for (unsigned j : fechas) {
            z = mover(z, j-previa);
            previa = j;
            if (j < minimo || z%9 != 2) continue;
            N m = (z-2)/9;
            int lado = 0;
            if (m >= k) {
                if (m%9 != 2) continue;
                m = (m-2)/9;
                lado = 1;
            }
            if (m<n || m>=k) continue;
            if (!profundidad) ++enlaces;
            largo = std::max(largo, 1+visitar(m, lado, profundidad+1));
        }
        return largo;
    }
};

void estudiar(unsigned h, bool primeras) {
    const N n = N(1)<<h;
    Franja f{n, std::max(28u,6*h/5+4), primeras};
    N testigo = 0;
    int lado = 0;
    unsigned mayor = 0;
    std::array<N,32> cuentas{};
    for (N k=n; k<2*n; ++k) {
        for (int a : {0, 1}) {
            unsigned largo = f.visitar(k,a,0);
            ++cuentas[largo];
            if (largo > mayor) {
                mayor = largo;
                testigo = k;
                lado = a;
            }
        }
    }
    std::cout << h << ' ' << f.minimo << ' ' << f.enlaces << ' ' << mayor
              << ' ' << testigo << ' ' << lado;
    for (unsigned d=0; d<=mayor; ++d) std::cout << ' ' << cuentas[d];
    std::cout << std::endl;
}

int main(int argc, char** argv) try {
    if (argc!=4) throw std::invalid_argument("uso: saltos_enlace desde hasta todas|primeras");
    unsigned desde = altura(argv[1]), hasta = altura(argv[2]);
    std::string_view modo = argv[3];
    if (desde > hasta || (modo!="todas" && modo!="primeras"))
        throw std::invalid_argument("rango vacío o modo incorrecto");
    iniciar();
    for (unsigned h=desde; h<=hasta; ++h) estudiar(h,modo=="primeras");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
