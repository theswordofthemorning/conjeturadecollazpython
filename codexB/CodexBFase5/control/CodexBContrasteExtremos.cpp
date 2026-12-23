// R132. Cálculo de contraste. Se parte de los destinos, se recuperan
// las palabras por sus preimágenes y se reconstruye el origen completo.
// No se lee la lista de candidatos del otro motor.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Small = std::uint32_t;
using Big = std::uint64_t;
using Wide = __uint128_t;
using Byte = std::uint8_t;
constexpr Small Q = 14348907; // 3^15
struct Semilla { Small r, g, t, modulo, p, grado; };
std::map<Small,std::vector<Semilla>> padres;
std::vector<Byte> ocupada(Q, 0);
std::vector<Byte> mejor[45];
std::array<std::vector<std::pair<Small,Small>>,1594323> salidas;
Big ensayos = 0, dudas = 0;

void verifica(bool b) {
    if (!b) throw std::logic_error("Inconsistencia en el segundo motor");
}

void lee(const char* ruta) {
    std::ifstream f(ruta);
    std::string linea;
    Small total = 0;
    mejor[16].resize(Q);
    while (std::getline(f,linea)) {
        std::istringstream s(linea);
        Small r; verifica(bool(s>>r));
        Small v = r, p = 0, base = 9, grado = 0;
        for (int i=0; i<=16; ++i) {
            // Preimagen lateral calculada en enteros, sin la tabla de restos 2 y 8.
            if (i == 0) grado += v%3 != 0;
            if (i == 16) break;
            if (v%2) {
                ++grado; ++p; base *= 3; v = (3*v+1)/2;
            } else {
                v /= 2;
                if (v%3 == 2 && ((2*v-1)/3)%3 != 0) ++grado;
            }
        }
        verifica(p>=11 && p<=16 && v<base && v%3);
        salidas[v%1594323].emplace_back(base,v);
        Small tritos = std::max(Q/base,1U);
        for (Small t=0; t<tritos; ++t) {
            Small x = (v + t*base) % Q;
            padres[x].push_back({r,v,t,base,p,grado});
            mejor[16][x] = std::max(mejor[16][x], Byte(grado));
            if (p<=12) ocupada[x] = 1;
        }
        ++total;
    }
    verifica(total == 6800);
}

int aporte(Small x) {
    return x%3 == 2 && ((2*x-1)/3)%3 != 0;
}

// Marcha hacia el futuro por máximos. La cobertura a fecha menor
// se calcula desde cada destino por el "o" de sus dos preimágenes.
// En la preimagen impar hacen falta los tres levantamientos.
void avanza(int i) {
    const auto& p = mejor[i-1];
    auto& t = mejor[i];
    t.resize(Q);
    std::vector<Byte> nueva = ocupada;
    for (Small x=1; x<Q; ++x) if (x%3 && !ocupada[x]) {
        Small v = (x+x)%Q;
        Byte a = p[v];
        nueva[x] = ocupada[v];
        if (x%3 == 2) {
            Small y = ((2*x-1)/3)%(Q/3);
            Small b = y+Q/3, c = b+Q/3;
            a = std::max({a,p[y],p[b],p[c]});
            nueva[x] |= ocupada[y] & ocupada[b] & ocupada[c];
        }
        if (a) t[x] = a+aporte(x);
    }
    ocupada.swap(nueva);
}

// Un testigo a tiempo estrictamente menor garantiza el descarte
// de toda la progresión cuando su módulo divide la precisión actual.
bool testigo(Wide z, Wide precision, int d) {
    if (d<0 || precision<1594323 || z%3==0) return false;
    for (auto [m,r] : salidas[z%1594323])
        if (precision>=m && z%m==r) return true;
    if (!d) return false;
    if (z%3==2 && testigo((z+z-1)/3,precision/3,d-1)) return true;
    return testigo(z+z,precision,d-1);
}

void evalua(const Semilla& a, int i, Small palabra, Small fin, unsigned pedido) {
    if (pedido>a.grado) return;
    ++ensayos;
    Wide z = a.g + a.t*a.modulo;
    Big u = std::max(Q/a.modulo,1U), t = a.t;
    Wide paso = Wide(a.modulo)*u;
    Small peso = a.p, g = a.grado;
    for (int d=16; d<i; ++d) {
        bool impar = palabra&1;
        if (z%2 != impar) { z += paso; t += u; }
        u *= 2;
        if (impar) { z = 3*z+1; paso *= 3; ++peso; }
        z /= 2;
        g += impar || aporte(z%Q);
        palabra >>= 1;
    }
    verifica(!palabra && z%Q==fin && g>=35 && z<paso && t<u);
    if (testigo(z,paso,i-17)) return;
    ++dudas;
    std::cout << a.r << ',' << i << ',' << g << ',' << t << ',' << u << ',' << peso << '\n';
}

void busca(Small x, int i, unsigned pedido, Small palabra, Small fin, int d) {
    if (mejor[i][x]<pedido) return;
    if (i==16) {
        for (const auto& a : padres.at(x)) evalua(a,d,palabra,fin,pedido);
        return;
    }
    pedido -= aporte(x);
    busca((x+x)%Q,i-1,pedido,palabra<<1,fin,d);
    if (x%3 == 2) {
        Small y = ((2*x-1)/3)%(Q/3);
        for (int a=0; a<3; ++a)
            busca(y+(Q/3)*a,i-1,pedido,2*palabra+1,fin,d);
    }
}
}

int main(int argc, char** argv) {
    verifica(argc==2);
    lee(argv[1]);
    std::cout << "r,i,g,t,s,p\n";
    for (int d=17; d<=44; ++d) {
        avanza(d);
        if (d<34) continue;
        for (Small x=1; x<Q; ++x)
            if (mejor[d][x]>=35) busca(x,d,35,0,x,d);
    }
    std::cerr << "Palabras reconstruidas " << ensayos << " restantes " << dudas << '\n';
}
