// Avocetas. Tiempo hasta la primera visita a cualquier valor ya cubierto
// por un origen menor. El resultado es temporal, en enteros de 16 bits
// en orden local. El índice 0 se reserva, el 1 no tiene rival.
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;
using Entero = uint64_t;

static Entero numero(const char* s, Entero menor, Entero mayor) {
    size_t i;
    const Entero n = stoull(s, &i);
    if (s[0] == '-' || s[i] || n < menor || n > mayor) throw invalid_argument(s);
    return n;
}

int main(int argc, char** argv) try {
    if (argc != 4) throw invalid_argument("limite plazo bloques");
    const Entero L = numero(argv[1], 2, 1ULL << 31);
    const Entero plazo = numero(argv[2], 1, 65534);
    const Entero trozos = numero(argv[3], 0, 64);
    vector<Entero> bits(L*trozos/64 + 1, 0);
    unordered_set<Entero> resto;
    vector<Entero> nuevos;
    vector<uint16_t> fechas(L+1);
    auto visto = [&](Entero y) {
        return y/64 < bits.size() ? (bits[y/64] >> (y%64)) & 1U : resto.count(y);
    };
    auto marca = [&](Entero y) {
        if (y/64 < bits.size()) bits[y/64] |= 1ULL << (y%64);
        else resto.insert(y);
    };
    marca(1);
    marca(2);
    fechas[1] = numeric_limits<uint16_t>::max();
    Entero total = 2;
    for (Entero n = 2; n <= L; ++n) {
        nuevos.clear();
        for (Entero y = n; !visto(y); ) {
            if (nuevos.size() >= plazo) throw runtime_error("sin enlace en " + to_string(n));
            nuevos.push_back(y);
            if (y%2) {
                if (y > (numeric_limits<Entero>::max()-1)/3) throw overflow_error("paso");
                y = (3*y+1)/2;
            } else y /= 2;
        }
        // Las visitas del propio intento no acortan el recorrido.
        for (Entero y : nuevos) marca(y);
        total += nuevos.size();
        fechas[n] = static_cast<uint16_t>(nuevos.size());
    }
    cerr << "extremo " << L << " valores " << total << " fuera " << resto.size() << '\n';
    cout.write(reinterpret_cast<const char*>(fechas.data()),
               static_cast<streamsize>(fechas.size()*sizeof(uint16_t)));
    if (!cout) throw runtime_error("salida truncada");
    return 0;
} catch (const exception& e) {
    cerr << e.what() << '\n';
    return 1;
}
