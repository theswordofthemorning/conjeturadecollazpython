// Codex B. Plazos exactos de R653 y R966 sobre el atajo de Collatz.
// Se exige verificar la llegada a 2 de todas las entradas. Una salida
// de error invalida el nivel. Todos los índices y tiempos empiezan en 0
// salvo las columnas, que empiezan en 1. El corte incluye el último paso.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>

using namespace std;
using N = uint64_t;
using Ampliado = __uint128_t;
constexpr unsigned PASOS = 12;
constexpr unsigned TABLA = 1U << 16;
constexpr unsigned MAXIMO = 4096;
constexpr N GRANDE = 1ULL << 54;
static_assert(PASOS <= 15 && TABLA > (2U << PASOS));

[[noreturn]] void falla(const char* motivo, N x, N y) {
    cerr << "Se interrumpe sin certificar el nivel. " << motivo << " " << x << " " << y << endl;
    abort();
}

struct Exceso {};

struct Resultado {
    unsigned q, p1, p2, prof, marca, tipo;
};

template<bool binario>
inline Resultado resume(unsigned p1, unsigned p2, unsigned m1, unsigned m2,
                         unsigned prof, unsigned tipo) {
    const unsigned m0 = max(p1, p2);
    if constexpr (binario) {
        unsigned q = min(m0, min(m1, m2));
        unsigned marca = (q == m0) + 2 * (q == m1) + 4 * (q == m2);
        return {q, p1, p2, prof, marca, tipo};
    } else {
        unsigned marca = (m0 == p1) + 2 * (m0 == p2);
        return {m0, p1, p2, prof, marca, tipo};
    }
}

struct Largo {
    Ampliado camino[MAXIMO + 1];
    unsigned h;

    void genera(N x) {
        h = 0;
        Ampliado y = camino[0] = x;
        while (y != 2) {
            if (y >= (Ampliado(1) << 126)) falla("altura en 128 bits", x, h);
            if (h + 1 >= MAXIMO) falla("plazo en 128 bits", x, h);
            y = (y >> 1) + (y & 1 ? y + 1 : 0);
            camino[++h] = y;
        }
    }
};

unsigned encuentro(const Largo& a, const Largo& b) {
    unsigned k = 0;
    while (k < min(a.h, b.h) && a.camino[a.h - k - 1] == b.camino[b.h - k - 1]) ++k;
    return max(a.h, b.h) - k;
}

template<bool binario>
[[gnu::noinline]] Resultado literal128(N i, unsigned altura, N x, N paso) {
    Largo a, b, c, e;
    a.genera(x);
    b.genera(x + paso);
    c.genera(x + 2 * paso);
    e.genera(x + 3 * paso);
    unsigned prof = max(max(a.h, b.h), max(c.h, e.h));
    unsigned p1 = encuentro(a, b), p2 = encuentro(c, e);
    unsigned m1 = 0, m2 = 0, tipo = 0;
    if constexpr (binario) {
        m1 = max(encuentro(a, c), encuentro(b, e));
        m2 = max(encuentro(a, e), encuentro(b, c));
        Ampliado z = i;
        for (unsigned j = 0; j < altura; ++j) {
            tipo += unsigned(z & 1);
            z = (z >> 1) + (z & 1 ? z + 1 : 0);
        }
    }
    Resultado r = resume<binario>(p1, p2, m1, m2, prof, tipo);
    #pragma omp critical(aviso)
    {
        cerr << "amplio " << (binario ? 2 : 3) << " " << altura << " " << i
             << " " << r.q << " " << p1 << " " << p2 << " " << prof << " " << r.marca << endl;
    }
    return r;
}

struct Salto {
    unsigned pendiente, termino;
};

uint8_t pesos[2U << PASOS];
Salto saltos[2U << PASOS];
uint16_t hasta_dos[TABLA];
#ifndef MAPA_DIRECTO
N finales[TABLA];
#endif

inline N paso(N x) {
    return (x >> 1) + (x & 1 ? x + 1 : 0);
}

void prepara() {
    for (unsigned j = 0; j <= PASOS; ++j) {
        unsigned base = 1U << j;
        for (unsigned i = 0; i < base; ++i) {
            N x = i;
            unsigned p = 1, w = 0;
            for (unsigned k = 0; k < j; ++k) {
                if (x & 1) { p *= 3; ++w; }
                x = paso(x);
            }
            pesos[base + i] = w;
            saltos[base + i] = {p, unsigned(x)};
        }
    }
    hasta_dos[1] = 1;
    hasta_dos[2] = 0;
    for (N x = 3; x < TABLA; ++x) {
        N y = x;
        unsigned i = 0;
        do {
            if (y >= GRANDE || i == MAXIMO) falla("tabla", x, y);
            y = paso(y);
            ++i;
        } while (y >= x);
        if (i + hasta_dos[y] >= MAXIMO) falla("plazo en tabla", x, y);
        hasta_dos[x] = i + hasta_dos[y];
    }
#ifndef MAPA_DIRECTO
    // El bit j es la paridad del nodo a distancia j+1 de la primera
    // llegada a 2. Se guardan como máximo las últimas 64 paridades.
    for (N x = 1; x < TABLA; ++x) {
        N y = x, s = 0;
        for (unsigned j = hasta_dos[x]; j; --j) {
            if (j <= 64) s |= (y & 1) << (j - 1);
            if (y >= GRANDE || y == 2) falla("tramo final", x, j);
            y = paso(y);
        }
        if (y != 2) falla("tramo final incompleto", x, y);
        finales[x] = s;
    }
#endif
}

// Para los saltos normales se usa la parte alta y baja de x. Si la
// multiplicación no cabe, nunca se usa el producto reducido módulo 2^64.
inline N salta(N x, unsigned j = PASOS) {
    const unsigned b = 1U << j;
    const Salto p = saltos[b + (unsigned(x) & (b - 1))];
    if (__builtin_expect(x >= GRANDE, 0)) {
        Ampliado v = Ampliado(x >> j) * p.pendiente + p.termino;
        if (v > numeric_limits<N>::max()) throw Exceso{};
        return N(v);
    }
    return (x >> j) * p.pendiente + p.termino;
}

struct Inicio {
    N x;
    unsigned profundidad;
#ifndef MAPA_DIRECTO
    unsigned longitud;
    N final;
#endif
};

inline Inicio origina(N x) {
    unsigned i = 0;
    N y = x;
    // y >= TABLA > 2 * 2^PASOS garantiza que el salto no pasa por 2.
    while (y >= TABLA) {
        y = salta(y);
        i += PASOS;
        if (__builtin_expect(i >= MAXIMO, 0)) falla("sin llegada", x, i);
    }
    i += hasta_dos[y];
    if (__builtin_expect(i >= MAXIMO, 0)) falla("plazo demasiado alto", x, i);
#ifndef MAPA_DIRECTO
    return {x, i, hasta_dos[y], finales[y]};
#else
    return {x, i};
#endif
}

inline N adelanta(N x, unsigned j) {
    while (j >= PASOS) {
        x = salta(x);
        j -= PASOS;
    }
    return salta(x, j);
}

// El primer punto común es el ancestro común más profundo en el árbol
// truncado en 2. Un encuentro posterior a 2 no acorta el plazo, pues
// el único antecedente positivo de 1 es 2.
inline unsigned pareja(Inicio a, Inicio b) {
#ifndef MAPA_DIRECTO
    // Un valor tiene a lo sumo un antecedente de cada paridad. Por
    // eso las paridades comunes desde 2 dan la profundidad de la cita.
    // Si los datos guardados no deciden, se recorren las dos ramas.
    const N dif = a.final ^ b.final;
    const unsigned k = min(a.longitud, b.longitud);
    if (dif) {
        unsigned j = __builtin_ctzll(dif);
        if (j < k) return max(a.profundidad, b.profundidad) - j;
    }
    if (k <= 64 && min(a.profundidad, b.profundidad) == k)
        return max(a.profundidad, b.profundidad) - k;
#endif
    if (a.profundidad < b.profundidad) swap(a, b);
    unsigned q = a.profundidad - b.profundidad;
    N x = adelanta(a.x, q), y = b.x;
    if (x == y) return q;
    for (;;) {
        N u = salta(x), v = salta(y);
        if (u == v) break;
        x = u;
        y = v;
        q += PASOS;
        if (__builtin_expect(q > a.profundidad, 0)) falla("no confluyen", a.x, b.x);
    }
    if (__builtin_expect((x | y) >= GRANDE, 0)) {
        for (unsigned i = 1; i <= PASOS; ++i)
            if (salta(x, i) == salta(y, i)) return q + i;
        falla("bloque grande", x, y);
    }
    // Máximo 12 pasos, por lo que x+1 crece a lo sumo por (3/2)^12.
    do {
        x = paso(x);
        y = paso(y);
        ++q;
    } while (x != y);
    return q;
}

// Para R653 las reservas usan la longitud binaria d, para R966
// se usa el mínimo d con 2^d >= D. No intervienen en el plazo mínimo.
constexpr unsigned CORTES[] = {3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16};
constexpr unsigned ZONAS = 128;
constexpr unsigned BAJOS = 256;
constexpr unsigned PREFIJOS = 729;
constexpr N BLOQUE = 1ULL << 18;
constexpr unsigned SIN_FECHA = 0;
constexpr N INFINITO = numeric_limits<N>::max();

struct Pico {
    N valor = 0;
    N donde = INFINITO;

    void anota(N v, N i) {
        if (v > valor || (v == valor && i < donde)) {
            valor = v;
            donde = i;
        }
    }
};

struct Serie {
    N n = 0, suma = 0, ahorro = 0;
    Pico mayor;
    N cortes[size(CORTES)]{};

    inline void anota(N i, unsigned v, unsigned profundidad, const unsigned* limites) {
        ++n;
        suma += v;
        ahorro += profundidad - v;
        mayor.anota(v, i);
        for (unsigned k = 0; k < size(CORTES); ++k) cortes[k] += v > limites[k];
    }

    void combina(const Serie& o) {
        n += o.n;
        suma += o.suma;
        ahorro += o.ahorro;
        mayor.anota(o.mayor.valor, o.mayor.donde);
        for (unsigned k = 0; k < size(CORTES); ++k) cortes[k] += o.cortes[k];
    }

    void imprime(ostream& f, const char* nombre, unsigned i) const {
        if (!n) return;
        f << nombre << " " << i << " " << n << " " << suma << " " << ahorro
          << " " << mayor.valor << " " << mayor.donde;
        for (auto v: cortes) f << " " << v;
        f << "\n";
    }
};

// Para cada u>0 se calcula el tramo más largo de fechas >=u.
// La pila conserva los tramos que aún pueden prolongarse. Cada
// entrada sale de la pila a lo sumo una vez.
struct Tramos {
    struct Entrada { unsigned u; N desde; };
    Entrada pila[MAXIMO];
    Pico mayor[MAXIMO]{};
    N prefijo[MAXIMO]{}, sufijo[MAXIMO]{};
    unsigned nivel = MAXIMO - 1, usados = 0;

    inline void agrega(N i, unsigned v) {
        N desde = i;
        while (nivel > v) prefijo[nivel--] = i;
        while (usados && pila[usados - 1].u > v) {
            auto p = pila[--usados];
            desde = p.desde;
            mayor[p.u].anota(i - desde, desde);
        }
        if (v && (!usados || pila[usados - 1].u != v))
            pila[usados++] = {v, desde};
    }

    void cierra(N n) {
        unsigned bajo = 1;
        for (unsigned i = 0; i < usados; ++i) {
            while (bajo <= pila[i].u) sufijo[bajo++] = n - pila[i].desde;
        }
        agrega(n, SIN_FECHA);
        for (unsigned k = MAXIMO - 1; k > 1; --k)
            mayor[k - 1].anota(mayor[k].valor, mayor[k].donde);
    }

    // Las coordenadas del bloque empiezan en 0. Al anexionar se
    // expresan como números de columna absolutos (primera columna 1).
    void anexa(const Tramos& otra, N ini, N n, N primero) {
        for (unsigned k = 1; k < MAXIMO; ++k) {
            if (otra.mayor[k].valor)
                mayor[k].anota(otra.mayor[k].valor, ini + otra.mayor[k].donde);
            N juntos = sufijo[k] + otra.prefijo[k];
            if (juntos) mayor[k].anota(juntos, ini - sufijo[k]);
            if (prefijo[k] == ini - primero) prefijo[k] += otra.prefijo[k];
            if (otra.sufijo[k] == n) sufijo[k] += n;
            else sufijo[k] = otra.sufijo[k];
        }
    }
};

struct Datos {
    N cuenta[MAXIMO]{}, primera[MAXIMO]{}, segunda[MAXIMO]{};
    N altura[MAXIMO]{}, rebaja[MAXIMO]{}, mascara[8]{};
    Serie posicion[ZONAS], digitos[PREFIJOS + 1], tipo[64], total;

    void combina(const Datos& d) {
        for (unsigned i = 0; i < MAXIMO; ++i) {
            cuenta[i] += d.cuenta[i];
            primera[i] += d.primera[i];
            segunda[i] += d.segunda[i];
            altura[i] += d.altura[i];
            rebaja[i] += d.rebaja[i];
        }
        for (unsigned i = 0; i < 8; ++i) mascara[i] += d.mascara[i];
        for (unsigned i = 0; i < ZONAS; ++i) posicion[i].combina(d.posicion[i]);
        for (unsigned i = 0; i <= PREFIJOS; ++i) digitos[i].combina(d.digitos[i]);
        for (unsigned i = 0; i < 64; ++i) tipo[i].combina(d.tipo[i]);
        total.combina(d.total);
    }

    void escribe(ostream& f, const Tramos& r) const {
        f << "cortes";
        for (unsigned k: CORTES) f << " " << k;
        f << "\n";
        total.imprime(f, "total", 0);
        for (unsigned i = 0; i < 8; ++i) f << "mascara " << i << " " << mascara[i] << "\n";
        for (unsigned i = 0; i < MAXIMO; ++i) {
            if (cuenta[i] || primera[i] || segunda[i] || altura[i] || rebaja[i])
                f << "hist " << i << " " << cuenta[i] << " " << primera[i] << " "
                  << segunda[i] << " " << altura[i] << " " << rebaja[i] << "\n";
            if (i && r.mayor[i].valor)
                f << "tramo " << i - 1 << " " << r.mayor[i].valor << " " << r.mayor[i].donde
                  << " " << r.prefijo[i] << " " << r.sufijo[i] << "\n";
        }
        for (unsigned i = 0; i < ZONAS; ++i) posicion[i].imprime(f, "zona", i);
        for (unsigned i = 0; i <= PREFIJOS; ++i) digitos[i].imprime(f, "resto", i);
        for (unsigned i = 0; i < 64; ++i) tipo[i].imprime(f, "tipo", i);
    }
};

inline unsigned peso(N x, unsigned d) {
    unsigned suma = 0;
    while (d > PASOS) {
        suma += pesos[(1U << PASOS) + (unsigned(x) & ((1U << PASOS) - 1))];
        x = salta(x);
        d -= PASOS;
    }
    return suma + pesos[(1U << d) + (unsigned(x) & ((1U << d) - 1))];
}

template<bool binario>
inline Resultado mide(N i, unsigned altura, N x, N distancia) {
    try {
        Inicio a = origina(x);
        Inicio b = origina(x + distancia);
        Inicio c = origina(x + 2 * distancia);
        Inicio e = origina(x + 3 * distancia);
        unsigned prof = max(max(a.profundidad, b.profundidad), max(c.profundidad, e.profundidad));
        unsigned p1 = pareja(a, b), p2 = pareja(c, e), m1 = 0, m2 = 0, tipo = 0;
        if constexpr (binario) {
            m1 = max(pareja(a, c), pareja(b, e));
            m2 = max(pareja(a, e), pareja(b, c));
            tipo = peso(i, altura);
        }
        return resume<binario>(p1, p2, m1, m2, prof, tipo);
    } catch (Exceso&) {
        return literal128<binario>(i, altura, x, distancia);
    }
}

struct Muestra {
    N i;
    unsigned q, primera, segunda, tope, mascara, tipo, resto;
};

template<bool binario>
void calcula(N D, unsigned altura, unsigned bits, N primero, N ultimo,
             unsigned hilos, N intervalo, ostream& f) {
    N columnas = binario ? D - 1 : 2 * D;
    const N distancia = binario ? D : 4 * D;
    unsigned limites[size(CORTES)];
    for (unsigned n = 0; n < size(CORTES); ++n) limites[n] = CORTES[n] * bits;
    f << "mapa " << (binario ? 2 : 3) << " " << altura << " " << bits << " " << D
      << " " << columnas << " " << primero << " " << ultimo << " " << intervalo << "\n";
    vector<Datos> trabajo(hilos);
    Tramos rachas;
    const N bloques = (ultimo - primero) / BLOQUE + 1;
    auto inicio = chrono::steady_clock::now();
    #pragma omp parallel for ordered schedule(dynamic,1) num_threads(hilos)
    for (N bloque = 0; bloque < bloques; ++bloque) {
        Datos& local = trabajo[omp_get_thread_num()];
        Tramos r;
        N ini = primero + BLOQUE * bloque;
        N fin = min(ultimo + 1, ini + BLOQUE);
        vector<Muestra> ejemplos;
        N prox = intervalo ? ini + (intervalo - (ini - 1) % intervalo) % intervalo : INFINITO;
        for (N i = ini; i < fin; ++i) {
            N x = binario ? i : 4 * i - 1;
            auto [q, p1, p2, prof, marca, tipo] = mide<binario>(i, altura, x, distancia);
            unsigned id;
            if constexpr (binario) {
                id = i % BAJOS;
            } else {
                N y = i;
                while (y % 3 == 0) {
                    y /= 3;
                    ++tipo;
                }
                id = tipo + 6 <= altura ? (y << tipo) % PREFIJOS : 0;
            }
            if (__builtin_expect(q > prof || p1 > prof || p2 > prof, 0)) falla("plazo", i, q);
            ++local.cuenta[q];
            ++local.primera[p1];
            ++local.segunda[p2];
            ++local.altura[prof];
            ++local.rebaja[prof - q];
            ++local.mascara[marca];
            unsigned j = ((i - 1) * ZONAS) / columnas;
            local.total.anota(i, q, prof, limites);
            local.posicion[j].anota(i, q, prof, limites);
            local.digitos[id].anota(i, q, prof, limites);
            local.tipo[tipo].anota(i, q, prof, limites);
            r.agrega(i - ini, q);
            if (i == prox) {
                ejemplos.push_back({i, q, p1, p2, prof, marca, tipo, id});
                prox += intervalo;
            }
        }
        r.cierra(fin - ini);
        #pragma omp ordered
        {
            rachas.anexa(r, ini, fin - ini, primero);
            for (const auto& m : ejemplos) {
                f << "dato " << m.i << " " << m.q << " " << m.primera << " " << m.segunda
                  << " " << m.tope << " " << m.mascara << " " << m.tipo << " " << m.resto << "\n";
            }
            if ((bloque + 1) % 4096 == 0) {
                double seg = chrono::duration<double>(chrono::steady_clock::now() - inicio).count();
                #pragma omp critical(aviso)
                cerr << (binario ? 'B' : 'T') << altura << " hasta " << fin - 1 << " de " << ultimo
                     << " a " << (fin - primero) / seg / 1e6 << " M/s" << endl;
            }
        }
    }
    for (unsigned i = 1; i < hilos; ++i) trabajo.front().combina(trabajo[i]);
    if (trabajo.front().total.n != ultimo - primero + 1) falla("cuenta total", primero, ultimo);
    trabajo.front().escribe(f, rachas);
    f << "fin " << trabajo.front().total.n << endl;
    double seg = chrono::duration<double>(chrono::steady_clock::now() - inicio).count();
    cerr << (binario ? 'B' : 'T') << altura << " " << ultimo - primero + 1 << " columnas, "
         << seg << " s, " << (ultimo + 1 - primero) / seg / 1e6 << " M/s, maximo "
         << trabajo.front().total.mayor.valor << endl;
}

N entero(const string& s) {
    N v;
    auto h = from_chars(s.data(), s.data() + s.size(), v);
    if (h.ec != errc{} || h.ptr != s.data() + s.size()) throw invalid_argument("entero decimal");
    return v;
}

int main(int argc, char** argv) {
    if (argc != 8) {
        cerr << "Uso: mapas 2|3 altura primero ultimo hilos intervalo salida\n"
             << "ultimo=0 hasta el final, intervalo=0 sin muestras\n";
        return 1;
    }
    try {
        N base = entero(argv[1]), h = entero(argv[2]), pri = entero(argv[3]), ult = entero(argv[4]);
        N hilos = entero(argv[5]), intervalo = entero(argv[6]);
        if (!((base == 2 && h >= 1 && h <= 44) || (base == 3 && h <= 27)) ||
            !hilos || hilos > 32 || intervalo > (1ULL << 48)) throw invalid_argument("parametros");
        N D = 1;
        for (unsigned i = 0; i < h; ++i) D *= base;
        unsigned bits = 0;
        while ((1ULL << bits) < D) ++bits;
        N columnas = base == 2 ? D - 1 : 2 * D;
        if (!ult) ult = columnas;
        if (pri < 1 || pri > ult || ult > columnas) throw invalid_argument("intervalo de columnas");
        if (ifstream(argv[7]).good()) throw invalid_argument("ya existe la salida");
        ofstream salida;
        salida.exceptions(ios::failbit | ios::badbit);
        salida.open(argv[7]);
        prepara();
        if (base == 2) calcula<true>(D, h, bits, pri, ult, hilos, intervalo, salida);
        else calcula<false>(D, h, bits, pri, ult, hilos, intervalo, salida);
        salida.close();
    } catch (const exception& e) {
        cerr << "Fallo: " << e.what() << endl;
        return 1;
    }
}
