// Avocetas. Primeras visitas para todos los intervalos [1,L] en un solo recorrido.
// C++17. El programa sólo emite un mapa completo si cada origen nuevo enlaza
// con la cuenca conocida. La falta de enlace hasta el límite aborta el cálculo.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using N = uint64_t;

[[noreturn]] void falla(const string& causa) {
    cerr << causa << '\n';
    exit(1);
}

unsigned entero(const string& s, unsigned a, unsigned b) {
    unsigned x = 0;
    auto r = from_chars(s.data(), s.data() + s.size(), x);
    if (r.ec != errc() || r.ptr != s.data() + s.size() || x < a || x > b)
        falla("Parámetro inválido " + s);
    return x;
}

N paso(N x) {
    if (!(x & 1)) return x / 2;
    if (x > (numeric_limits<N>::max() - 1) / 3) falla("Se supera el entero de 64 bits");
    return (3*x + 1) / 2;
}

struct Valor {
    uint16_t fecha = 0;
    uint16_t vuelta = 0;  // Cero indica que el vértice aún no se ha registrado.
};

struct Mapa {
    vector<Valor> zona;
    unordered_map<N, Valor> fuera;
    vector<N> nacen;
    N cardinal = 0, maximo = 0, mejoras = 0;
    unsigned ultimo = 0, vuelta = 0, tope;
    vector<N> tramo;

    Mapa(size_t longitud, unsigned k) : zona(longitud), nacen(k + 2), tope(k) {
        agrega(1, 0, 2);
        agrega(2, 1, 2);
        // Los dos vértices iniciales pertenecen al ciclo, sin tramo de entrada.
        valor(2).vuelta = 2;
    }

    Valor& valor(N n) {
        return n < zona.size() ? zona[n] : fuera[n];
    }

    void agrega(N y, unsigned j, unsigned u) {
        if (u > tope || j >= u) falla("El plazo de repetición excede el máximo");
        Valor& v = valor(y);
        if (v.vuelta) falla("Se ha insertado un vértice dos veces");
        v.fecha = static_cast<uint16_t>(j);
        v.vuelta = static_cast<uint16_t>(u - j);
        ++nacen[j];
        ++cardinal;
        maximo = max(maximo, y);
        ultimo = max(ultimo, j);
        vuelta = max(vuelta, u);
    }

    // Devuelve la primera fecha en que gana un origen anterior. Primero
    // comprueba que el camino se une al grafo. Después extiende las mejoras.
    unsigned anade(unsigned n) {
        N y = n;
        tramo.clear();
        while (!valor(y).vuelta) {
            if (tramo.size() >= tope)
                falla("No se vio enlace para el origen " + to_string(n));
            tramo.push_back(y);
            y = paso(y);
        }
        unsigned j = static_cast<unsigned>(tramo.size());
        unsigned u = j + valor(y).vuelta;
        if (u > tope) falla("El plazo de repetición excede el máximo en " + to_string(n));
        for (unsigned i = 0; i < j; ++i) agrega(tramo[i], i, u);
        for (;;) {
            Valor& v = valor(y);
            if (!v.vuelta || j >= u) falla("Incoherencia al alcanzar el grafo");
            if (v.fecha <= j) break;
            --nacen[v.fecha];
            v.fecha = static_cast<uint16_t>(j);
            ++nacen[j];
            ++mejoras;
            y = paso(y);
            ++j;
        }
        while (!nacen[ultimo]) --ultimo;
        if (!j || nacen[0] != n || ultimo >= vuelta)
            falla("Incoherencia de las primeras visitas");
        return j;
    }
};

struct Marca {
    unsigned cuantos = 0, primero = 0, ultimo = 0;

    void registra(unsigned n) {
        if (!cuantos) primero = n;
        ++cuantos;
        ultimo = n;
    }

    void escribe() const {
        cout << ',' << cuantos << ',' << primero << ',' << ultimo;
    }
};

struct Grupo {
    Marca cierre, franja;
    unsigned hasta_enlace = 0, esperan = 0, primero_libre = 0;
    unsigned cantidad = 0, minimo = 0, ultimo_todos = 0, ultima_vuelta = 0;
    N suma = 0, mezcla = 0;

    void gana(unsigned n) {
        if (!cantidad) minimo = n;
        ++cantidad;
        suma += n;
        mezcla ^= n;
    }
};

int main(int argc, char** argv) {
    if (argc < 5) falla("Uso: programa limite plazo factor fechas|intervalos [L...]");
    unsigned limite = entero(argv[1], 2, 1u << 27);
    unsigned plazo = entero(argv[2], 2, 65534);
    unsigned factor = entero(argv[3], 0, 8);
    string modo = argv[4];
    if (modo != "intervalos" && modo != "fechas") falla("Modo desconocido");
    vector<unsigned> muestra;
    for (int i = 5; i < argc; ++i) {
        unsigned x = entero(argv[i], 2, limite);
        if (!muestra.empty() && muestra.back() >= x) falla("Orden de los intervalos");
        muestra.push_back(x);
    }
    if (!muestra.empty() && modo != "intervalos") falla("Se necesita el modo intervalos");
    if (modo == "intervalos" && muestra.empty() && limite > 1000000)
        falla("Elija los extremos de la muestra grande");
    size_t siguiente = 0;
    vector<Grupo> grupos(plazo + 1);
    Mapa mapa(size_t(limite) * factor, plazo);
    deque<pair<unsigned,unsigned>> altos;
    unsigned todos = 0, primer_enlace = 0;
    N coste = 0;
    if (modo == "intervalos")
        cout << "L,perdida,cierre,franja,todos,vuelta,cardinal,maximo,mejoras,ultimos,enlace,plazo_enlaces\n";
    for (unsigned n = 2; n <= limite; ++n) {
        unsigned j = mapa.anade(n);
        unsigned union_previa = static_cast<unsigned>(mapa.tramo.size());
        if (union_previa > j) falla("Una reunión sin plazo superó el plazo del socio");
        primer_enlace = max(primer_enlace, union_previa);
        coste += j;
        todos = max(todos, j);
        while (!altos.empty() && altos.back().second <= j) altos.pop_back();
        altos.emplace_back(n, j);
        while (altos.front().first <= 2*n/3) altos.pop_front();
        unsigned f = altos.front().second, c = mapa.ultimo + 1;
        if (c > f || f > todos || todos >= mapa.vuelta ||
            coste + 2 != mapa.cardinal + mapa.mejoras)
            falla("Falló el control de plazos en " + to_string(n));
        if (modo == "fechas") {
            grupos[primer_enlace].hasta_enlace = n;
            for (unsigned d = 0; d < union_previa; ++d) {
                if (!grupos[d].esperan) grupos[d].primero_libre = n;
                ++grupos[d].esperan;
            }
            grupos[c].cierre.registra(n);
            grupos[f].franja.registra(n);
            grupos[todos].ultimo_todos = n;
            grupos[mapa.vuelta].ultima_vuelta = n;
            for (unsigned d = 0; d < j; ++d) grupos[d].gana(n);
        } else if (muestra.empty() || (siguiente < muestra.size() && n == muestra[siguiente])) {
            if (!muestra.empty()) ++siguiente;
            cout << n << ',' << j << ',' << c << ',' << f << ',' << todos << ','
                 << mapa.vuelta << ',' << mapa.cardinal << ',' << mapa.maximo << ','
                 << mapa.mejoras << ',' << mapa.nacen[mapa.ultimo] << ','
                 << union_previa << ',' << primer_enlace << '\n';
        }
    }
    if (modo == "fechas") {
        cout << "d,cierres,primer_cierre,ultimo_cierre,franjas,primera_franja,ultima_franja,"
             << "hasta_cierre,hasta_franja,hasta_todos,hasta_vuelta,ganan,minimo,suma,xor,hasta_enlace,esperan,primero_libre\n";
        unsigned c = 0, f = 0, t = 0, v = 0, a = 0;
        for (unsigned d = 0; d <= mapa.vuelta; ++d) {
            const Grupo& g = grupos[d];
            c = max(c, g.cierre.ultimo);
            f = max(f, g.franja.ultimo);
            t = max(t, g.ultimo_todos);
            v = max(v, g.ultima_vuelta);
            if (v > t || t > f || f > c) falla("La cadena de extremos no se conserva");
            a = max(a, g.hasta_enlace);
            if (a < t || (d >= 2 && a > c)) falla("Orden del primer enlace");
            cout << d;
            g.cierre.escribe();
            g.franja.escribe();
            cout << ',' << c << ',' << f << ',' << t << ',' << v << ','
                 << g.cantidad << ',' << g.minimo << ',' << g.suma << ',' << g.mezcla << ',' << a << ',' << g.esperan << ','
                 << g.primero_libre << '\n';
        }
    }
    cerr << "L=" << limite << " cardinal=" << mapa.cardinal << " maximo=" << mapa.maximo
         << " mejoras=" << mapa.mejoras << " visitas=" << coste << " vuelta=" << mapa.vuelta << '\n';
    return cout ? 0 : 1;
}
