// Codex B. Lista de R1193 por palabras de paridad leídas desde el corte.
// C++17, OpenMP, enteros de 128 bits. Sólo se publican filas completas.
// Uso: programa primer_d ultimo_d hilos tritos detalles
// tritos=0 elige el número de dígitos de partición. detalles=1 añade
// las líneas F d w y copias q diametro para la comparación con el cálculo directo.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>

using namespace std;
using N = uint64_t;
using Grande = __uint128_t;
constexpr unsigned ALTURA = 38;
constexpr unsigned PLAZO = 4096;
constexpr N LIMITE_GRUPO = 24000000;
constexpr N TOPE = numeric_limits<N>::max();

[[noreturn]] void falla(const char* texto) {
    cerr << "Interrumpido, descartar el resultado. " << texto << endl;
    abort();
}

unsigned numero(const char* s, unsigned a, unsigned b) {
    unsigned v = 0;
    const char* fin = s + char_traits<char>::length(s);
    auto r = from_chars(s, fin, v);
    if (r.ec != errc() || r.ptr != fin || v < a || v > b) falla("Parámetro fuera de rango");
    return v;
}

struct Viaje {
    Grande pasos[PLAZO + 1];
    unsigned largo;
    bool amplio;

    void genera(N x) {
        largo = 0;
        amplio = false;
        Grande z = pasos[0] = x;
        while (z != 2) {
            if (largo == PLAZO || z >= (Grande(1) << 126)) falla("Límite de trayectoria");
            z = (z & 1) ? (3*z + 1)/2 : z/2;
            amplio |= z > TOPE;
            pasos[++largo] = z;
        }
    }
};

pair<N, bool> plazo(N x, N y) {
    Viaje a, b;
    a.genera(x);
    b.genera(y);
    unsigned k = 0;
    while (k < min(a.largo, b.largo) &&
           a.pasos[a.largo-k-1] == b.pasos[b.largo-k-1]) ++k;
    return {max(a.largo, b.largo) - k, a.amplio || b.amplio};
}

struct Cuenta {
    N indices=0, firmas=0, anteriores=0, bajas=0, conservadas=0, copias=0, unicas=0;
    N max_copias=0, q=0, primera=0, peores=0, suma=0, suma_q=0, amplias=0;

    N dobles=0, triples=0, multiples=0, diametro=0, ejemplo=0, mas=0;

    void extremos(N y, N ancho, N x, N veces) {
        if (ancho > diametro || (ancho == diametro && (!ejemplo || y < ejemplo))) {
            diametro = ancho;
            ejemplo = y;
        }
        if (veces > max_copias || (veces == max_copias && (!mas || x < mas))) {
            max_copias = veces;
            mas = x;
        }
    }

    void peor(N coste, N y, N n) {
        if (!n || coste < q) return;
        if (coste > q || !peores) {
            q = coste;
            primera = y;
            peores = n;
        } else {
            primera = min(primera, y);
            peores += n;
        }
    }

    void junta(const Cuenta& otra) {
        indices += otra.indices;
        firmas += otra.firmas;
        anteriores += otra.anteriores;
        bajas += otra.bajas;
        conservadas += otra.conservadas;
        copias += otra.copias;
        unicas += otra.unicas;
        dobles += otra.dobles;
        triples += otra.triples;
        multiples += otra.multiples;
        if (otra.conservadas)
            extremos(otra.ejemplo, otra.diametro, otra.mas, otra.max_copias);
        peor(otra.q, otra.primera, otra.peores);
        // Los dos controles de suma se acumulan módulo 2^64.
        suma += otra.suma;
        suma_q += otra.suma_q;
        amplias += otra.amplias;
    }

    void escribe(unsigned d, unsigned w) const {
        cout << d << ',' << w << ',' << indices << ',' << firmas << ',' << anteriores << ','
             << bajas << ',' << conservadas << ',' << copias << ',' << unicas << ','
             << max_copias << ',' << q << ',' << primera << ',' << peores << ','
             << suma << ',' << suma_q << ',' << amplias << ',' << dobles << ',' << triples
             << ',' << multiples << ',' << diametro << ',' << ejemplo << ',' << mas << endl;
    }
};

struct Rama {
    unsigned t, k;
    N y, c, umbral;
    bool impar;
};

struct Grupo {
    vector<Rama> raices;
    N cantidad=0;
};

struct Nivel {
    const unsigned d, w, r;
    N tres[ALTURA+1]{}, combinaciones[ALTURA+1][ALTURA+1]{};
    N incremento[ALTURA][ALTURA]{};
    N M, P;
    vector<Grupo> grupos;

    Nivel(unsigned altura, unsigned peso, unsigned tritos)
        : d(altura), w(peso), r(min(w, tritos)) {
        tres[0] = 1;
        combinaciones[0][0] = 1;
        for (unsigned j=1; j<=d; ++j) {
            tres[j] = 3*tres[j-1];
            combinaciones[j][0] = 1;
            for (unsigned k=1; k<=j; ++k)
                combinaciones[j][k] = combinaciones[j-1][k] + combinaciones[j-1][k-1];
        }
        M = tres[w];
        P = tres[r];
        if (M / P > TOPE / 64) falla("Se necesitan más tritos");
        N inverso = 1;
        for (unsigned t=0; t<d; ++t) {
            inverso = (inverso + (inverso & 1 ? M : 0)) / 2;
            for (unsigned k=0; k<w; ++k)
                incremento[t][k] = tres[k]*(inverso % tres[w-k]);
        }
        grupos.resize(P);
        reparte({0, 0, 0, 0, N(1)<<d, false});
    }

    // Se antepone un bit de paridad. En el sufijo de t pasos se tiene
    // 2^t Y = 3^k X + c. Se exige X>=2^d. El umbral se mide en Y.
    template<bool impar>
    inline Rama agrega(const Rama& a) const {
        unsigned t = a.t + 1, k = a.k + unsigned(impar);
        N c = 2*a.c + (impar ? tres[a.k] : 0);
        N y = a.y + (impar ? incremento[a.t][a.k] : 0);
        if (y >= M) y -= M;
        N exigencia = (tres[k] << (d-t)) + ((c + (N(1)<<t) - 1) >> t);
        return {t, k, y, c, max(a.umbral, exigencia), impar};
    }

    // Todos los sumandos restantes de la salida son múltiplos de P.
    void reparte(const Rama& a) {
        if (a.k == r) {
            Grupo& grupo = grupos[a.y % P];
            grupo.raices.push_back(a);
            grupo.cantidad += combinaciones[d-a.t][w-a.k];
            return;
        }
        if (d-a.t > w-a.k) reparte(agrega<false>(a));
        if (a.k < w) reparte(agrega<true>(a));
    }

    void enumera(const Rama& a, vector<N>& codigos) const {
        if (a.t == d) {
            // 0 indica una copia par, 1 una impar con bajada, desde 2 una que resiste.
            N tipo = !a.impar ? 0 : (a.y+3*M < a.umbral ? 1 : 2);
            // Para una copia que resiste se guarda el desplazamiento
            // floor(2^d y / M)-i=floor(c/M). Dentro de una firma su
            // diferencia da la distancia exacta entre índices.
            if (tipo == 2) {
                N desplazamiento = a.c / M;
                if (3*desplazamiento >= 4*w) falla("Cota de desplazamiento");
                tipo += desplazamiento;
            }
            if (tipo >= 64) falla("Seis bits insuficientes");
            codigos.push_back((a.y / P)*64 + tipo);
            return;
        }
        if (d-a.t > w-a.k) enumera(agrega<false>(a), codigos);
        if (a.k < w) enumera(agrega<true>(a), codigos);
    }

    Cuenta procesa(const Grupo& grupo, N resto, bool detalles) const {
        Cuenta res;
        if (!grupo.cantidad) return res;
        if (grupo.cantidad > LIMITE_GRUPO) falla("Grupo muy grande. Aumentar tritos");
        vector<N> codigos;
        codigos.reserve(grupo.cantidad);
        for (const Rama& a: grupo.raices) enumera(a, codigos);
        res.indices = codigos.size();
        if (res.indices != grupo.cantidad) falla("Conteo de palabras en un grupo");
        sort(codigos.begin(), codigos.end());
        for (size_t i=0, fin; i<codigos.size(); i=fin) {
            N y = (codigos[i] >> 6)*P + resto;
            fin = i+1;
            while (fin < codigos.size() && (codigos[fin] >> 6) == (codigos[i] >> 6)) ++fin;
            ++res.firmas;
            N tipo = codigos[i] & 63;
            if (!tipo) ++res.anteriores;
            else if (tipo == 1) ++res.bajas;
            else {
                ++res.conservadas;
                N veces = fin-i;
                res.copias += veces;
                res.unicas += veces == 1;
                res.dobles += veces == 2;
                res.triples += veces == 3;
                res.multiples += veces >= 4;
                N ancho = (codigos[fin-1] & 63) - tipo;
                if (ancho % 2 || ancho < 2*(veces-1)) falla("Distancia de copias");
                res.extremos(y, ancho, y, veces);
                auto [q, amplio] = plazo(y+2*M, y+3*M);
                res.peor(q, y, 1);
                res.suma += y;
                res.suma_q += y*q;
                res.amplias += amplio;
                if (detalles) {
                    #pragma omp critical(salida)
                    cout << "F " << d << ' ' << w << ' ' << y << ' ' << veces << ' ' << q << ' ' << ancho << '\n';
                }
            }
        }
        return res;
    }

    Cuenta ejecuta(unsigned hilos, bool detalles) const {
        vector<Cuenta> subgrupos(P);
        #pragma omp parallel for schedule(dynamic,1) num_threads(hilos)
        for (N j=0; j<P; ++j) subgrupos[j] = procesa(grupos[j], j, detalles);
        Cuenta total;
        for (const auto& c: subgrupos) total.junta(c);
        if (total.indices != combinaciones[d][w] ||
            total.anteriores+total.bajas+total.conservadas != total.firmas)
            falla("Conteo total de un peso");
        return total;
    }
};

int main(int argc, char** argv) {
    if (argc != 6) falla("Se esperan primer_d ultimo_d hilos tritos detalles");
    unsigned primero = numero(argv[1], 0, ALTURA);
    unsigned ultimo = numero(argv[2], primero, ALTURA);
    unsigned hilos = numero(argv[3], 1, 8);
    unsigned tritos = numero(argv[4], 0, 9);
    bool detalles = numero(argv[5], 0, 1);
    if (detalles && ultimo > 20) falla("Demasiado detalle para la salida de control");
    cout << "d,w,indices,firmas,anteriores,bajas,conservadas,copias,unicas,max_copias,"
         << "q,primera,peores,suma,suma_q,amplias,dobles,triples,multiples,diametro,ejemplo,mas"
         << endl;
    for (unsigned d=primero; d<=ultimo; ++d) {
        unsigned r = tritos ? tritos : (d<=16 ? 2 : d<=23 ? 4 : d<=29 ? 6 : d<=35 ? 8 : 9);
        N M = 1;
        for (unsigned w=1; w<=d; ++w) {
            M *= 3;
            if (4*M <= (N(1)<<d)) continue;
            Nivel nivel(d, w, r);
            Cuenta total = nivel.ejecuta(hilos, detalles);
            total.escribe(d, w);
        }
    }
    return cout ? 0 : 1;
}
