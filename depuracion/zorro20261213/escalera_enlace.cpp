// Control independiente por orden creciente de índices.
// Sólo hay que recordar el máximo desde cada lado de un índice menor.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using N = std::uint64_t;
using Byte = std::uint8_t;
using Fila = std::array<Byte, 2>;

int altura(std::string_view texto) {
    int h;
    auto fin = texto.data()+texto.size();
    auto r = std::from_chars(texto.data(), fin, h);
    if (r.ec != std::errc{} || r.ptr != fin || h < 1 || h > 26)
        throw std::invalid_argument("altura fuera de rango");
    return h;
}

void estudiar(int h, bool primeras) {
    const N n = N(1)<<h;
    const int minimo = std::max(28, 6*h/5+4);
    std::vector<Fila> previas(n);
    std::array<N, 94> cuentas{};
    std::array<bool, 94> permitida{};
    for (int j : {29,32,35,37,40,43,46,48,51,54,59,62,65,70,73,81,92})
        permitida[j] = j >= minimo;
    N enlaces = 0, testigo = 0;
    int lado = 0, mayor = 0;
    for (N k=n; k<2*n; ++k) {
        const N x=9*k+2, y=81*k+20;
        for (int a : {0, 1}) {
            N z = a ? y : x;
            int largo = 0;
            for (int j=1; j<=92; ++j) {
                if (z >= (N(1)<<62)) throw std::overflow_error("paso");
                z = (z>>1) + (z&1)*(z+1);
                if (primeras) {
                    bool y_previo = z < y && z%81 == 20;
                    bool x_previo = z < x && z%9 == 2;
                    if (!y_previo && !x_previo) continue;
                    if (permitida[j]) {
                        N m = y_previo ? z/81 : z/9;
                        if (m >= n) {
                            ++enlaces;
                            largo = 1+previas[m-n][y_previo];
                        }
                    }
                    break;
                }
                if (!permitida[j]) continue;
                if (z >= 9*n+2 && z < x && (z-2)%9 == 0) {
                    ++enlaces;
                    largo = std::max(largo, 1+previas[(z-2)/9-n][0]);
                }
                if (z >= 81*n+20 && z < y && (z-20)%81 == 0) {
                    ++enlaces;
                    largo = std::max(largo, 1+previas[(z-20)/81-n][1]);
                }
            }
            if (largo >= int(cuentas.size())) throw std::overflow_error("longitud");
            ++cuentas[largo];
            previas[k-n][a] = Byte(largo);
            if (largo > mayor) {
                mayor = largo;
                testigo = k;
                lado = a;
            }
        }
    }
    std::cout << h << ' ' << minimo << ' ' << enlaces << ' ' << mayor
              << ' ' << testigo << ' ' << lado;
    for (int d=0; d<=mayor; ++d) std::cout << ' ' << cuentas[d];
    std::cout << std::endl;
}

int main(int argc, char** argv) try {
    if (argc!=4) throw std::invalid_argument("uso: escalera_enlace desde hasta todas|primeras");
    const int desde = altura(argv[1]), hasta = altura(argv[2]);
    std::string_view modo = argv[3];
    if (modo!="todas" && modo!="primeras") throw std::invalid_argument("modo");
    if (desde > hasta) throw std::invalid_argument("rango vacío");
    for (int h=desde; h<=hasta; ++h) estudiar(h, modo=="primeras");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
