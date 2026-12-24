// Avocetas. Mínimos de prefijos firmes por bloques binarios.
// Entradas D, p, bloques extra y fichero con los umbrales U[0..D+p*extra].
// Opcionalmente índice de parte desde cero y número de partes.
// Se evalúan todos los positivos estrictamente menores que 2^D.
// Incluye 2^D en las conclusiones desde d=1, pues su primer paso es par.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = uint32_t;
using N = uint64_t;
using L = __uint128_t;

struct Ficha {
    I resto, valor, peso, factor;
};

struct Franja {
    I minimo, valor, peso, factor;
};

struct Fila {
    N cantidad = 0, primero = numeric_limits<N>::max();
    void agrega(N n) {
        ++cantidad;
        primero = min(primero, n);
    }
};

struct Barrido {
    I D, p, h, tramos, base, mascara;
    vector<I> U;
    vector<N> tres;
    vector<Franja> tabla;
    vector<vector<Ficha>> candidatas;
    vector<Fila> filas;
    N hojas = 0, prefijos = 0, repartidos = 0;
    I parte = 0, total = 1;
    Barrido(I bits, I ancho, I extra, const char* ruta)
        : D(bits), p(ancho), h(D-p), tramos(extra), base(1U<<p), mascara(base-1),
          U(D+p*tramos+1), tres(h+1), tabla((tramos+1)*base),
          candidatas(h+1), filas(tramos+1) {
        ifstream archivo(ruta);
        for (I j = 0; j < U.size(); ++j) {
            if (!(archivo >> U[j]) || U[j] > j ||
                    (j && (U[j] < U[j-1] || U[j] > U[j-1]+1)))
                throw invalid_argument("Umbral no válido");
        }
        tres[0] = 1;
        for (I a = 1; a <= h; ++a) tres[a] = 3*tres[a-1];
        if (tres[h] > (numeric_limits<N>::max() >> p))
            throw invalid_argument("Demasiados bits para el bloque inicial");
        for (I r = 0; r < base; ++r) {
            I y = r, w = 0, q = 1;
            for (I j = 1; j <= p; ++j) {
                if (y & 1) {
                    y = 3*y+1;
                    q *= 3;
                    ++w;
                }
                y /= 2;
                for (I e = 0; e <= tramos; ++e) {
                    auto& f = tabla[e*base+r];
                    I u = U[h+e*p+j];
                    if (u > w) f.minimo = max(f.minimo, u-w);
                    if (j == p) {
                        f.valor = y;
                        f.factor = q;
                        f.peso = w;
                    }
                }
            }
            for (I a = U[h]; a <= h; ++a) {
                const auto& f = tabla[r];
                if (a >= f.minimo) candidatas[a].push_back({r, y, w, q});
            }
        }
    }

    inline void continua(N n, L y, I w) {
        for (I e = 1; e <= tramos; ++e) {
            const auto& f = tabla[e*base+(I(y)&mascara)];
            if (w < f.minimo) return;
            filas[e].agrega(n);
            if (y >> 110) throw overflow_error("Visita demasiado grande");
            y = (y >> p)*f.factor+f.valor;
            w += f.peso;
        }
    }

    void ultimos(N i, N y, I w) {
        ++prefijos;
        N paso = tres[w];
        // Los 2^p valores y + 3^w b recorren exactamente todos los
        // restos. Se ensayan sólo los restos que conservan la firmeza.
        I v = 1;
        for (I j = 0; j < p; ++j) {
            if ((I(paso)*v-1) & (1U<<j)) v += (1U<<j);
        }
        if (((v*I(paso))&mascara) != 1) throw logic_error("Residuo");
        hojas += candidatas[w].size();
        for (auto f : candidatas[w]) {
            I b = ((f.resto-I(y))*v)&mascara;
            N n = i+(N(b)<<h);
            N z = (y+paso*b)>>p;
            if (n < filas[0].primero) filas[0].primero = n;
            continua(n, L(z)*f.factor+f.valor, w+f.peso);
        }
    }

    void recorre(I d, N i, N y, I w) {
        if (d == min(h, 20U) && repartidos++ % total != parte) return;
        if (d == h) {
            ultimos(i, y, w);
            return;
        }
        for (I b = 0; b <= 1; ++b) {
            N z = y + tres[w]*b;
            I impar = z & 1U;
            if (w + impar >= U[d+1])
                recorre(d+1, i+(N(b)<<d), (impar ? 3*z+1 : z)/2, w+impar);
        }
    }

    void ejecuta() {
        recorre(0, 0, 0, 0);
        filas[0].cantidad = hojas;
        cout << "bits,altura,firmes,primero\n";
        for (I i = 0; i < filas.size(); ++i) {
            const auto& f = filas[i];
            cout << D << ',' << D+p*i << ',' << f.cantidad << ',';
            if (f.cantidad) cout << f.primero;
            cout << '\n';
            if (!f.cantidad) break;
        }
        cerr << "d=" << h << " firmes=" << prefijos << " d=" << D
             << " firmes=" << hojas << '\n';
    }
};

int main(int argc, char** argv) {
    try {
        if (argc != 5 && argc != 7) throw invalid_argument("Uso: programa D p bloques umbrales [parte total]");
        auto leer = [](string s, I maximo) {
            if (s.empty() || s.find_first_not_of("0123456789") != string::npos
                    || stoull(s) > maximo) throw invalid_argument("Parámetro");
            return I(stoull(s));
        };
        I D = leer(argv[1], 46), p = leer(argv[2], 16), tramos = leer(argv[3], 160);
        if (!tramos || p < 4 || D <= p || D-p > 32)
            throw invalid_argument("Se exige 4<=p<=16 y 1<=D-p<=32");
        Barrido c(D, p, tramos, argv[4]);
        if (argc == 7) {
            c.parte = leer(argv[5], 1023);
            c.total = leer(argv[6], 1024);
            if (c.parte >= c.total) throw invalid_argument("Parte incorrecta");
        }
        c.ejecuta();
        return cout.good() ? 0 : 1;
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
