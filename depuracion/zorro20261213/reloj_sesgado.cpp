// Cota certificada de la media del signo de discordancia de Cigarras.
// Sólo enteros. La tabla de 15 bits necesita dos vectores de 512 MiB.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Entero = std::int64_t;
using Fila = std::vector<std::int32_t>;
constexpr Entero escala = 10000000;
constexpr Entero total = 50000;
constexpr Entero impar = 31239;
constexpr Entero par = total - impar;

int periodo(int n) {
    return n == 1 ? 1 : std::max(2, 1 << (n - 2));
}

int mitad(int d, int modulo) {
    // La división es exacta también con numerador negativo.
    return ((d / 2) % modulo + modulo) % modulo;
}

Entero techo(Entero suma) {
    return (suma + total - 1) / total;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Uso: reloj_sesgado bits pasos_adicionales\n";
        return 1;
    }
    const int bits = std::atoi(argv[1]);
    const int pasos = std::atoi(argv[2]);
    if (bits < 4 || bits > 15 || pasos < 0 || pasos > 50) return 2;
    Fila antes = {-static_cast<int>(escala)};
    for (int n = 2; n <= bits + pasos; ++n) {
        const bool cota = n > bits;
        const int nivel = std::min(n, bits);
        const int columnas = 1 << (nivel - 1);
        const int mitad_columnas = columnas / 2;
        const int filas = periodo(nivel);
        const int alto = cota ? filas : periodo(nivel - 1);
        const int ancho = cota ? columnas : mitad_columnas;
        std::vector<int> tres(filas, 1);
        for (int j = 1; j < filas; ++j)
            tres[j] = (3 * tres[j - 1]) % (2 * columnas);
        Fila ahora(filas * columnas);
        #pragma omp parallel for schedule(static)
        for (int j = 0; j < filas; ++j) {
            const int a = tres[j];
            const int b = tres[(j + filas - 1) % filas];
            for (int d = 0; d < columnas; ++d) {
                const bool cambia = d % 2 == 1;
                const int u = ((j + cambia) % alto) * ancho;
                const int v = ((j + alto - cambia) % alto) * ancho;
                const int x = mitad(3*d + 1 - (cambia ? 0 : a), columnas);
                const int y = mitad(d - (cambia ? b : 0), columnas);
                Entero valor;
                if (!cota) {
                    // F_n(j,d) cambia de signo al desplazar d en 2^(n-1).
                    const Entero izq = antes[u + x % ancho] * (x < ancho ? 1 : -1);
                    const Entero der = antes[v + y % ancho] * (y < ancho ? 1 : -1);
                    valor = (impar * izq + par * der) / total;
                    // Cada truncamiento añade a lo sumo una unidad de error.
                    if (n == bits) valor = std::abs(valor) + bits - 1;
                } else {
                    // Al levantar d, las dos columnas cambian juntas.
                    const Entero uno = impar * antes[u+x] + par * antes[v+y];
                    const Entero dos = impar * antes[u+(x ^ mitad_columnas)]
                                     + par * antes[v+(y ^ mitad_columnas)];
                    valor = techo(std::max(uno, dos));
                }
                ahora[j * columnas + d] = static_cast<std::int32_t>(valor);
            }
        }
        antes.swap(ahora);
    }
    const int columnas = 1 << (bits - 1);
    for (int j = 0; j < periodo(bits); ++j) {
        const auto inicio = antes.begin() + j * columnas;
        std::cout << *std::max_element(inicio, inicio + columnas) << '\n';
    }
}
