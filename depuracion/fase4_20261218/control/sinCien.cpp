// Control independiente. Se enumeran palabras de partida en orden directo.
// No se almacenan ni se identifican estados de la pareja de recorridos.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

using Entero = std::int64_t;
constexpr int limite = 34;
std::array<Entero, limite+1> tres;
struct Cuenta {
    Entero total = 0, con_socio = 0, altas = 0, altas_con_socio = 0;
};
std::array<Cuenta, limite+1> tabla;

constexpr Entero dos(int j) { return Entero(1) << j; }

// ¿Existe una constante admisible c' > c, con c' = c (mod 3^w)?
// c puede ser negativo después de quitar posiciones finales.
bool existe(int d, int w, Entero c) {
    if (w == 0) return c < 0;
    // Último impar en la posición i (la primera es cero).
    int r = int((c % 3 + 3) % 3);
    if (r == 0) return false;
    int i = d-1;
    if (1 + (i & 1) != r) --i;
    for (; i >= w-1; i -= 2) {
        // El máximo pone los w impares juntos al final del tramo 0..i.
        Entero maximo = (tres[w] - dos(w)) * dos(i+1-w);
        if (maximo < c + tres[w]) break;
        if (existe(i, w-1, (c-dos(i))/3)) return true;
    }
    return false;
}

// ceros es -1 antes del primer impar y luego 0 o 1.
void palabras(int d, int w, Entero c, int ceros, bool alta) {
    if (d > 0) {
        auto &fila = tabla[d];
        ++fila.total;
        fila.altas += alta;
        if (existe(d,w,c)) {
            ++fila.con_socio;
            fila.altas_con_socio += alta;
        }
    }
    if (d == limite) return;
    if (ceros != 1)
        palabras(d+1, w, c, ceros < 0 ? -1 : 1, alta && tres[w] > dos(d+1));
    palabras(d+1, w+1, 3*c+dos(d), 0, alta && tres[w+1] > dos(d+1));
}

int main() {
    tres[0] = 1;
    for (int i=1; i<=limite; ++i) tres[i] = 3*tres[i-1];
    palabras(0,0,0,-1,true);
    std::cout << "fecha,sin_100,con_socio,altas,altas_con_socio\n";
    for (int i=1; i<=limite; ++i) {
        const auto &fila = tabla[i];
        std::cout << i << ',' << fila.total << ',' << fila.con_socio
                  << ',' << fila.altas << ',' << fila.altas_con_socio << '\n';
        assert((fila.con_socio > 0) == (i >= 32));
        assert((fila.altas_con_socio > 0) == (i >= 34));
    }
}
