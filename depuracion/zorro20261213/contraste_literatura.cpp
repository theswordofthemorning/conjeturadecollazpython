// Contraste por restos consecutivos, máximos hasta 1 e inventario por sumidero.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>

using N = std::uint64_t;

static N paso(N x) {
    if (x > (std::numeric_limits<N>::max()-1)/3)
        throw std::overflow_error("paso");
    return (x + (x & 1)*(2*x+1))/2;
}

static bool juntos(N a, N h) {
    N b = a+648, p = 0, q = 0;
    for (N j=0; j<h; ++j) {
        p += a&1;
        q += b&1;
        a = paso(a);
        b = paso(b);
        if (a == b) return p == q;
    }
    return false;
}

static N pico(N x, N H) {
    N mayor = 0;
    for (N j=0; j<4096; ++j) {
        if (j>H) mayor = std::max(mayor, x);
        if (x == 1) return mayor;
        x = paso(x);
    }
    throw std::runtime_error("límite del control hasta uno");
}

static void contar(const std::string &ruta, N h) {
    N L = 2ULL<<h, H = h+h/5;
    N reunidos=0, exceso=0, fuera=0, recientes=0, base=0, ambas=0, maximo=0;
    for (N r=0; r<L/2; ++r) {
        reunidos += juntos(r, h);
        exceso += pico(9*(L/2+r)+2, H) > (9*L+1)/16;
    }
    std::ifstream uniones(ruta+"/p"+std::to_string(h)+".raices");
    std::ifstream datos(ruta+"/base"+std::to_string(h));
    if (!uniones || !datos) throw std::runtime_error("faltan archivos");
    N s, d, m, t, hojas, izq, masa, a, b, ancha;
    std::int64_t v;
    std::map<N,N> llegada;
    while (uniones >> s >> d) {
        if (!llegada.emplace(s,d).second) throw std::runtime_error("duplicado");
    }
    // "base" usa la franja ancha. Sólo "crucebase" da la mitad nueva por mínimo bruto.
    std::ifstream mitad(ruta+"/crucebase"+std::to_string(h));
    std::map<N,N> cantidad;
    while (mitad >> m >> v >> t >> izq >> masa >> a >> b) {
        if (!cantidad.emplace(m,masa).second) throw std::runtime_error("mínimo repetido");
    }
    if (!mitad.eof()) throw std::runtime_error("cruce");
    while (datos >> s >> v >> m >> t >> hojas >> izq >> ancha >> a >> b) {
        masa = cantidad.at(m);
        if (masa > ancha) throw std::runtime_error("franja");
        if (s == 1 || !masa) continue;
        if (v <= 0) throw std::runtime_error("sin elegido");
        fuera += masa;
        maximo = std::max(maximo, masa);
        if (static_cast<N>(v)>=L) recientes += masa;
        if (llegada.at(s) == 1) {
            base += masa;
            if (static_cast<N>(v)>=L) ambas += masa;
        }
    }
    if (!uniones.eof() || !datos.eof() || !fuera) throw std::runtime_error("datos");
    std::cout << h << " " << reunidos << " " << exceso << " " << fuera
              << " " << recientes << " " << base << " " << ambas << " " << maximo << "\n";
}

int main(int argc, char **argv) {
    if (argc != 4) throw std::invalid_argument("ruta altura_inicial altura_final");
    N primero = std::stoull(argv[2]), ultimo = std::stoull(argv[3]);
    if (primero<13 || primero>ultimo || ultimo>21) throw std::invalid_argument("alturas");
    for (N h=primero; h<=ultimo; ++h) contar(argv[1],h);
}
