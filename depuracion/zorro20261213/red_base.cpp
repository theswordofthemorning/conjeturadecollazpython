// Un único padre. Cobertura de unidades por T^j(574085+3^13 t).
// g++ -O3 -std=c++17 -fopenmp red_base.cpp -o /tmp/red_base
// /tmp/red_base 58 8 16 4
// Argumentos: pasos, última tabla completa de impares, límite de impares, hilos.
// La tabla 7 ocupa 2,33 GB y la 8 ocupa 6,98 GB. Coexisten sólo al pasar de 7 a 8.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using Entero = std::uint64_t;
using Tabla = std::vector<std::uint8_t>;
constexpr Entero centro = 574085;
constexpr Entero salto = 1594323;
constexpr Entero periodo = 1062882;
constexpr int niveles = 24;

// Se omiten los múltiplos de 3 en las tablas completas.
static Entero indice(Entero a) {
    return a-1-a/3;
}

static Entero unidad(Entero i) {
    return i+i/2+1;
}

struct Conteos {
    std::array<Entero, niveles> faltan{}, ultimo{};

    void sumar(const Conteos& otra) {
        for (int i = 0; i < niveles; i++) {
            faltan[i] += otra.faltan[i];
            ultimo[i] = std::max(ultimo[i], otra.ultimo[i]);
        }
    }
};

struct Cobertura {
    int pasos, corte, limite;
    std::array<Entero, niveles> modulo{}, unidades{};
    Tabla tabla;

    Cobertura(int h, int c, int k) : pasos(h), corte(c), limite(k) {
        modulo[0] = salto;
        unidades[0] = periodo;
        for (int j = 1; j <= limite; j++) {
            modulo[j] = 3*modulo[j-1];
            unidades[j] = 3*unidades[j-1];
        }
    }

    // Barrer cada segmento del ciclo de mitades desde un origen conocido.
    // Las distancias mayores o iguales a 255 se representan por 255.
    void llenar(int k) {
        Tabla siguiente(unidades[k]);
        const Entero m = modulo[k];
        int maximo = 0;
        Entero errores = 0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:errores)
        for (Entero b = 0; b < unidades[k]/periodo; b++) {
            Entero y = centro+b*salto;
            int coste = 0;
            for (Entero j = 0; j < periodo; j++) {
                if (k && y%3 == 2) {
                    Entero u = (2*y-1)/3;
                    if (u >= m/3) {
                        u -= m/3;
                    }
                    if (u%3) {
                        coste = std::min(coste, 1+tabla[indice(u)]);
                    }
                }
                siguiente[indice(y)] = std::min(255, coste);
                y = (y+(y%2)*m)/2;
                coste++;
            }
            errores += (y%salto != centro);
        }

        // Segunda pasada en orden natural. Cotejar la ecuación de Bellman
        // en cada unidad, sin usar la enumeración por segmentos ni sus índices.
        #pragma omp parallel for reduction(max:maximo) reduction(+:errores)
        for (Entero i = 0; i < unidades[k]; i++) {
            const Entero a = unidad(i);
            Entero z = (2*a)%m;
            int d = 1+siguiente[2*(z/3)+(z%3-1)];
            if (k && (a%9 == 2 || a%9 == 8)) {
                Entero u = z/3;
                d = std::min(d, 1+tabla[2*(u/3)+(u%3-1)]);
            }
            if (a%salto == centro) {
                d = 0;
            }
            d = std::min(d, 255);
            errores += (d != siguiente[i]);
            maximo = std::max(maximo, d);
        }
        if (errores) {
            throw std::logic_error("Ecuación de distancias incorrecta");
        }
        tabla.swap(siguiente);
        std::cout << "tabla " << k << " unidades " << unidades[k]
                  << " máximo truncado " << maximo << " discrepancias " << errores
                  << std::endl;
    }

    // Preguntar por el primer impar contando desde el destino hacia atrás.
    // La rama sin impares adicionales ya está en la tabla.
    bool cubre(Entero y, int k, int h) const {
        if (tabla[indice(y%modulo[corte])] <= h) {
            return true;
        }
        if (k <= corte || h <= corte) {
            return false;
        }
        for (int j = 1; j <= h; j++) {
            y += y;
            if (y >= modulo[k]) {
                y -= modulo[k];
            }
            if (y%9 == 4 || y%9 == 7) {
                // y representa 2^j veces el destino módulo 3^(13+k).
                if (cubre((y-1)/3, k-1, h-j)) {
                    return true;
                }
            }
        }
        return false;
    }

    void abrir(Entero y, int k, Conteos& total) const {
        total.faltan[k]++;
        total.ultimo[k] = std::max(total.ultimo[k], y);
        if (k < limite) {
            for (int b = 0; b < 3; b++) {
                Entero u = y+b*modulo[k];
                if (!cubre(u, k+1, pasos)) {
                    abrir(u, k+1, total);
                }
            }
        }
    }

    Conteos medir() {
        for (int k = 0; k <= corte; k++) {
            llenar(k);
        }
        Conteos total;
        #pragma omp parallel
        {
            Conteos parcial;
            #pragma omp for schedule(dynamic,16384)
            for (Entero i = 0; i < unidades[corte]; i++) {
                if (tabla[i] > pasos) {
                    abrir(unidad(i), corte, parcial);
                }
            }
            #pragma omp critical
            total.sumar(parcial);
        }
        return total;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Uso: red_base pasos corte limite hilos\n";
        return 2;
    }
    int h = std::atoi(argv[1]);
    int c = std::atoi(argv[2]);
    int k = std::atoi(argv[3]);
    int hilos = std::atoi(argv[4]);
    if (h < 0 || h > 254 || c < 0 || c > 8 || k < c || k >= niveles || hilos < 1) {
        return 2;
    }
    #ifdef _OPENMP
    omp_set_num_threads(hilos);
    #endif
    Cobertura prueba(h, c, k);
    Conteos total = prueba.medir();
    for (int j = c; j <= k; j++) {
        std::cout << "pasos " << h << " impares " << j << " sin cubrir "
                  << total.faltan[j] << " de " << prueba.unidades[j]
                  << " último " << total.ultimo[j] << '\n';
    }
}
