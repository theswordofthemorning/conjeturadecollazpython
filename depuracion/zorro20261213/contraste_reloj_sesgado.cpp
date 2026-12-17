// Segundo cálculo. El estado guarda el multiplicador impar, sin exponente
// ni simetría de signo. La transición sale de aplicar T a ambos términos.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>

using Valor = std::int32_t;
using Grande = std::int64_t;

int indice(int a, int bits) {
    if (bits <= 2) return (a >> 1) & (bits - 1);
    return ((a >> 3) * 2 + ((a >> 1) & 1)) % (1 << (bits - 2));
}

int representante(int i, int bits) {
    return bits == 2 ? 2*i+1 : 8*(i/2) + 2*(i%2) + 1;
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    int limite = std::atoi(argv[1]), extra = std::atoi(argv[2]);
    if (limite < 4 || limite > 15 || extra < 0 || extra > 50) return 2;
    std::vector<Valor> tabla = {-10000000,10000000};
    for (int ronda = 2; ronda <= limite + extra; ronda++) {
        const int bits = std::min(ronda, limite);
        const int filas = bits == 2 ? 2 : (1 << (bits - 2));
        const int modulo = 1 << bits;
        const int mitad = modulo/2;
        const bool reducir = ronda == limite;
        const bool mayorar = ronda > limite;
        const int ancho = (reducir || mayorar) ? mitad : modulo;
        const int bits_antes = mayorar ? limite : bits-1;
        std::vector<Valor> nueva(filas * ancho, 0);
        #pragma omp parallel for schedule(dynamic,16)
        for (int i = 0; i < filas; ++i) {
            int a = representante(i, bits);
            int fila[2][2], resta[2][2];
            for (int u = 0; u <= 1; ++u) {
                for (int v = 0; v <= 1; ++v) {
                    int b = (u ? 3 : 1) * a;
                    if (v) {
                        while (b%3) b += modulo;
                        b /= 3;
                    }
                    b %= modulo;
                    fila[u][v] = indice(b, bits_antes) * mitad;
                    resta[u][v] = u-b*v;
                }
            }
            for (int d = 0; d < modulo; ++d) {
                Grande suma = 0;
                for (int u = 0; u <= 1; ++u) {
                    int v = (d+u) % 2;
                    int sig = ((u ? 3 : 1)*d + resta[u][v] + modulo) / 2;
                    suma += Grande(u ? 62478 : 37522) * tabla[fila[u][v] + sig % mitad];
                }
                Valor valor = static_cast<Valor>(mayorar ? (suma+99999)/100000 : suma/100000);
                if (reducir) valor = std::abs(valor) + limite-1;
                Valor& casilla = nueva[i*ancho + d%ancho];
                if (mayorar || reducir) casilla = std::max(casilla, valor);
                else casilla = valor;
            }
        }
        tabla.swap(nueva);
    }
    int ancho = 1 << (limite-1);
    int a = 1;
    for (int j = 0; j < (1 << (limite-2)); ++j) {
        auto inicio = tabla.begin() + indice(a, limite)*ancho;
        std::cout << *std::max_element(inicio, inicio+ancho) << '\n';
        a = 3*a % (2*ancho);
    }
}
