// Codex B · R300. Comparación directa de las desigualdades de
// IndiceOnce.Conos.Finita. Lectura secuencial del origen en
// orden de m. Se omiten los índices comprimidos del generador.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Natural = std::uint64_t;
using Celda = std::uint32_t;
constexpr Natural t = 387420489, filas = 3*t, periodo = 9*t;
constexpr Natural escala = 16777216;
static_assert((1ULL<<32)*100000000 < std::numeric_limits<Natural>::max());

struct Coeficientes {
    int p, q;
    Natural A, B, C;
    std::array<Natural, 3> margen{UINT64_MAX, UINT64_MAX, UINT64_MAX};
    std::array<Natural, 3> lugar{};
    std::array<Natural, 3> total{};
};

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("se requiere el vector");
    const Celda orden = 1;
    if (*reinterpret_cast<const std::uint8_t*>(&orden) != 1)
        throw std::runtime_error("se requieren enteros little endian");
    std::vector<Celda> v(filas);
    std::ifstream archivo(argv[1], std::ios::binary);
    if (!archivo.read(reinterpret_cast<char*>(v.data()), filas*sizeof(Celda))
        || archivo.peek() != std::char_traits<char>::eof())
        throw std::runtime_error("tamaño del vector incorrecto");
    auto extremos = std::minmax_element(v.begin(), v.end());
    const auto menor = *extremos.first, mayor = *extremos.second;
    std::cout << "Filas " << filas << ", mínimo " << menor << ", máximo " << mayor << '\n';
    if (menor != 2127 || mayor != 8387342) throw std::runtime_error("extremos");
    std::array<Coeficientes, 2> pesos{{
        {91, 100, 4751659,12912955,24264030},
        {41, 45, 4744345,12908828,24274964}
    }};
    auto valor = [&](Natural m)->Natural {
        if (m%3 != 2) throw std::logic_error("fila fuera de la clase");
        return v[(m%periodo)/3];
    };
    for (Natural m=2; m<periodo; m+=3) {
        const Natural r=m%9, j=r/3, izquierda=escala*valor(m), directo=valor(4*m);
        Natural auxiliar=0;
        if (r!=5) {
            const Natural padre = r==2 ? (4*m-2)/3 : (2*m-1)/3;
            auxiliar = std::min({valor(padre),valor(padre+3*t),valor(padre+6*t)});
        }
        for (auto& f: pesos) {
            const Natural derecha=f.A*directo+(r==2 ? f.B : f.C)*auxiliar;
            if (izquierda>derecha) throw std::runtime_error("fila negativa en "+std::to_string(m));
            const Natural d=derecha-izquierda;
            if (d<f.margen[j]) {
                f.margen[j]=d;
                f.lugar[j]=m;
            }
            ++f.total[j];
        }
    }
    for (auto& f: pesos) {
        std::cout << "Exponente " << f.p << '/' << f.q << ", numeradores "
                  << f.A << ' ' << f.B << ' ' << f.C << ", denominador " << escala << '\n';
        for (int j=0; j<3; ++j) {
            if (f.total[j]!=t) throw std::logic_error("recuento incompleto");
            std::cout << "Resto " << j*3+2 << ", filas " << f.total[j]
                      << ", margen mínimo " << f.margen[j] << ", primero " << f.lugar[j] << '\n';
        }
    }
}

