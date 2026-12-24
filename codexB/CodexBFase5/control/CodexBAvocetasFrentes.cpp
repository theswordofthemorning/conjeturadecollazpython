// Avocetas. Pares mínimos de plazos a los que el origen n se junta
// con un origen menor. Se exige el primer descenso de todos los orígenes
// de 2 a L. Si falla, el ensayo termina con código de error.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using Entero = uint64_t;
using Fecha = uint16_t;
constexpr Fecha falta = numeric_limits<Fecha>::max();

static unsigned numero(const string& s, unsigned a, unsigned b) {
    unsigned n = 0;
    auto r = from_chars(s.data(), s.data()+s.size(), n);
    if (r.ec != errc() || r.ptr != s.data()+s.size() || n<a || n>b)
        throw invalid_argument(s);
    return n;
}

static Entero paso(Entero n) {
    if (n%2 == 0) return n/2;
    if (n > (numeric_limits<Entero>::max()-1)/3) throw overflow_error("paso");
    return (3*n+1)/2;
}

struct Dato {
    unsigned primero = 0, ultimo = 0, cantidad = 0;
    unsigned anticipados = 0, ventaja = 0, testigo = 0;
    Entero suma = 0;
    unsigned o_exclusiva = 0;

    void agrega(unsigned n, unsigned ahorro) {
        if (!cantidad) primero = n;
        ++cantidad;
        ultimo = n;
        suma += n;
        o_exclusiva ^= n;
        if (ahorro) ++anticipados;
        if (ahorro > ventaja) {
            ventaja = ahorro;
            testigo = n;
        }
    }
};

struct Estudio {
    vector<Fecha> zona;
    unordered_map<Entero, Fecha> externos;
    vector<Entero> camino;
    vector<pair<Fecha, Fecha>> pares;
    unordered_map<string, Dato> grupos;
    unsigned limite;
    bool directo;

    Estudio(size_t tamano, unsigned tope, bool mostrar)
        : zona(tamano, falta), limite(tope), directo(mostrar) {
        hora(1)=0;
        hora(2)=1;
    }

    Fecha& hora(Entero y) {
        if (y < zona.size()) return zona[y];
        return externos.try_emplace(y, falta).first->second;
    }

    void estudia(unsigned n) {
        camino.clear();
        pares.clear();
        Entero y = n;
        Fecha mejor = falta;
        unsigned cuadrado = falta, simultaneo = falta;
        for (unsigned d=0; ; ++d) {
            if (d > limite) throw runtime_error("sin descenso en " + to_string(n));
            const Fecha k = hora(y);
            if ((k == 0) != (y < n)) throw logic_error("se alteró la base");
            if (k < mejor) {
                pares.emplace_back(static_cast<Fecha>(d), k);
                mejor = k;
                cuadrado = min(cuadrado, max(d, static_cast<unsigned>(k)));
            }
            if (simultaneo == falta && k <= d) simultaneo = d;
            if (y < n) break;
            camino.push_back(y);
            y = paso(y);
        }
        if (mejor || simultaneo == falta || cuadrado > simultaneo)
            throw logic_error("faltan plazos");
        // Una fecha anterior igual o mejor cubre toda la continuación.
        for (size_t i=0; i<camino.size(); ++i) {
            Fecha& k = hora(camino[i]);
            if (k <= i) break;
            k = static_cast<Fecha>(i);
        }
        string clave;
        for (auto [d,k] : pares) {
            if (!clave.empty()) clave += ' ';
            clave += to_string(d);
            clave += '/';
            clave += to_string(k);
        }
        if (directo) {
            cout << n << ',' << simultaneo << ',' << cuadrado << ',' << clave << '\n';
        } else {
            grupos[clave].agrega(n, simultaneo-cuadrado);
        }
    }

    void resumen() const {
        vector<const pair<const string,Dato>*> serie;
        for (auto& g : grupos) serie.push_back(&g);
        sort(serie.begin(), serie.end(), [](const auto* a, const auto* b) {
            return a->second.primero < b->second.primero;
        });
        cout << "primero,ultimo,cantidad,suma,xor,anticipados,ventaja,testigo,pares\n";
        for (const auto* g : serie) {
            const Dato& d = g->second;
            cout << d.primero << ',' << d.ultimo << ',' << d.cantidad << ',' << d.suma
                 << ',' << d.o_exclusiva << ',' << d.anticipados << ',' << d.ventaja
                 << ',' << d.testigo << ',' << g->first << '\n';
        }
    }
};

int main(int argc, char** argv) try {
    if (argc != 5) throw invalid_argument("L tope factor directo|resumen");
    unsigned L = numero(argv[1], 2, 1U<<31);
    unsigned tope = numero(argv[2], 1, falta-1);
    unsigned factor = numero(argv[3], 0, 32);
    string modo = argv[4];
    bool mostrar = modo == "directo";
    if (!mostrar && modo != "resumen") throw invalid_argument(modo);
    Estudio estudio(static_cast<size_t>(L)*factor+1, tope, mostrar);
    if (mostrar) cout << "n,simultaneo,cuadrado,pares\n";
    for (unsigned n=2; n<=L; ++n) estudio.estudia(n);
    if (!mostrar) estudio.resumen();
    if (!cout) throw runtime_error("salida truncada");
    return 0;
} catch (const exception& e) {
    cerr << e.what() << '\n';
    return 1;
}
