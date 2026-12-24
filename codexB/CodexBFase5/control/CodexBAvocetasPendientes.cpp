// Filtro de casos tempranos del mapa binario. R1055 a R1058.
// Uso: programa peso_inferior peso_superior. Recorrido inclusivo.
// Sólo se descartan intervalos sin solución. Una candidata requiere
// examen posterior con enteros exactos. No se usan logaritmos reales.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Entero = __int128_t;
using Natural = std::uint64_t;
constexpr int bits = 60;
constexpr Entero H = Entero(1) << bits;
constexpr int reserva = 52;

void exige(bool condicion, const char *descripcion) {
    if (!condicion) throw std::runtime_error(descripcion);
}

struct Potencia {
    Natural mantisa;
    int exponente;
    int indice;
};

std::vector<Potencia> prepara(int hasta) {
    // Se encierra 3^a/2^j entre dos fracciones con denominador G.
    // Se detiene el programa si se pierde la garantía de j o de dos
    // unidades de error a escala H. Incluye a=0 y la última potencia.
    const Entero G = H << reserva;
    Entero lo = G, hi = G;
    int j = 0;
    std::vector<Potencia> tabla;
    tabla.reserve(hasta + 1);
    for (int a = 0; a <= hasta; ++a) {
        exige(G <= lo && lo <= hi && hi < 2*G, "exponente binario incierto");
        Entero u = lo >> reserva;
        exige(hi <= (u+2) << reserva, "precision insuficiente");
        tabla.push_back({static_cast<Natural>(u), j, a});
        lo *= 3;
        hi *= 3;
        const int paso = lo >= 4*G ? 2 : 1;
        j += paso;
        lo >>= paso;
        hi = (hi + (1 << paso) - 1) >> paso;
    }
    std::sort(tabla.begin(), tabla.end(), [](const Potencia &x, const Potencia &y) {
        return x.mantisa < y.mantisa;
    });
    return tabla;
}

int piso_binario(Entero x) {
    exige(x > 0, "extremo no positivo");
    const Natural superior = static_cast<Natural>(x >> 64);
    return superior ? 63 + std::bit_width(superior) :
                      std::bit_width(static_cast<Natural>(x)) - 1;
}

Entero techo(Entero x, Entero y) {
    return (x+y-1) / y;  // Ambos no negativos, y positivo.
}

struct Cuenta {
    Natural primeras = 0, buscas = 0, cruces = 0, compatibles = 0;
    Natural menor = static_cast<Natural>(H);
};

struct Filtro {
    const std::vector<Potencia> &tabla;
    const int hasta;
    const Entero error;
    Cuenta cuenta;

    void segunda(int p, int q, int n, int a, int r, int s, Entero izq, Entero der) {
        // Para z=y/3^w en [izq/H,der/H], se tiene
        // (z+s-error/H)/(z+r) <= 3^b/2^m <= (z+s)/(z+r).
        // Como exactamente uno de r y s es cero, conocemos la
        // monotonía. Se redondean los extremos hacia fuera.
        const Entero l = r ? izq : der;
        const Entero u = r ? der : izq;
        const Entero L = (l+H*s-error)*H / (l+H*r);
        const Entero U = techo((u+H*s)*H, u+H*r);
        exige(0 < L && L <= U && U <= 4*H*H, "intervalo de la segunda pendiente");
        const int e1 = piso_binario(L) - bits;
        const int e2 = piso_binario(U) - bits;
        for (int e = e1; e <= e2; ++e) {
            // Mantisas admisibles a escala H para el exponente e.
            const Entero inf = e < 0 ? L << (-e) : L >> e;
            const Entero sup = e < 0 ? std::min(U, (2*H) >> (-e)) << (-e) :
                                       techo(U, Entero(1) << e);
            exige(0 < inf && inf <= 2*H && inf <= sup, "mantisas exteriores");
            const Natural desde = static_cast<Natural>(std::max(H, inf-2));
            const Natural final = static_cast<Natural>(std::min(2*H-1, sup));
            ++cuenta.buscas;
            auto it = std::lower_bound(tabla.begin(), tabla.end(), desde,
                [](const Potencia &x, Natural y) { return x.mantisa < y; });
            for (; it != tabla.end() && it->mantisa <= final; ++it) {
                const int b = it->indice;
                const int m = it->exponente - e;
                // Una visita de un paso exige r=1, s=2. Esta pareja contiene cero.
                if (m < 2 || m < b || m > 4*hasta+1) continue;
                ++cuenta.cruces;
                if (n >= m ? (a < b || a-b > n-m) : (b < a || b-a > m-n)) continue;
                ++cuenta.compatibles;
                std::cout << "candidata " << p << " " << q << " " << n << " " << a
                          << " " << r << " " << s << " " << m << " " << b << "\n";
            }
        }
    }

    void recorre() {
        // La pareja sin índice cero tiene 1/4 <= 3^a/2^n <= 3.
        // Para lo primero basta error/H <= 1/4. La segunda pareja
        // usa el índice cero y el índice positivo que queda.
        for (const auto &[mantisa, j, a] : tabla) {
            for (int e = -2; e <= 1; ++e) {
                const int n = j - e;
                if (n < 1 || n < a || n > 4*hasta+1) continue;
                // u <= H*3^a/2^n <= u+4.
                const Entero u = (e < 0) ? Entero(mantisa) >> (-e) : Entero(mantisa) << e;
                for (int p = 1; p <= 3; ++p) {
                    for (int q = 1; q <= 3; ++q) {
                        if (p == q) continue;
                        if (n == 1 && !(p == 1 && q == 2 && a == 1)) continue;
                        // -error-16 <= (u-H)z+up-Hq <= 0, 0<z<1.
                        Entero k = u-H;
                        Entero hi = H*q-u*p, lo = hi-error-16;
                        if (k == 0) {
                            exige(hi < 0 || lo > 0, "primera pendiente indeterminada");
                            continue;
                        }
                        if (k < 0) {
                            k = -k;
                            std::swap(lo, hi);
                            lo = -lo;
                            hi = -hi;
                        }
                        if (hi <= 0 || lo >= k) continue;
                        const Entero izq = std::max(Entero(0), lo)*H/k;
                        const Entero der = techo(std::min(k, hi)*H, k);
                        exige(error < izq && izq <= der && der <= H, "cerca del cero");
                        ++cuenta.primeras;
                        cuenta.menor = std::min(cuenta.menor, static_cast<Natural>(izq));
                        const int x = 6-p-q;
                        segunda(p, q, n, a, 0, x, izq, der);
                        segunda(p, q, n, a, x, 0, izq, der);
                    }
                }
            }
        }
    }
};

int parametro(const char *cadena) {
    std::size_t fin;
    int n = std::stoi(cadena, &fin);
    exige(cadena[fin] == '\0', "argumento no entero");
    return n;
}

int main(int argc, char **argv) {
    try {
        exige(argc == 3, "uso: filtro peso_inferior peso_superior");
        const int desde = parametro(argv[1]);
        const int hasta = parametro(argv[2]);
        exige(2 <= desde && desde <= hasta && hasta <= (std::numeric_limits<int>::max()-8)/4,
              "rango de pesos");
        const auto tabla = prepara(hasta);
        Filtro f{tabla, hasta, H >> std::min(bits, desde), {}};
        f.recorre();
        const auto &c = f.cuenta;
        std::cout << "pesos " << desde << " " << hasta << " primeras " << c.primeras
                  << " busquedas " << c.buscas << " cruces " << c.cruces
                  << " candidatas " << c.compatibles << " minimo " << c.menor << "\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
