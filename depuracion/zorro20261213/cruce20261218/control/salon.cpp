// Dos ramas por parámetro, tres ventanas de observación. Se conserva
// exactamente el valor de T hasta el primer 1 de cada rama y hasta 2K.
// Una ausencia de llegada dentro del límite aborta el ensayo completo.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using N = uint64_t;
using Alto = unsigned __int128;

constexpr array<int,15> fases = {1,5,7,10,17,25,37,55,82,41,61,91,136,68,34};
constexpr array<const char*,4> parejas = {"centro0","centro8","fila19","piloto"};
constexpr array<const char*,4> grupos = {"primera","segunda","cerca","lejos"};
constexpr array<const char*,3> ventanas = {"antes","despues","ruta"};

int ceros(Alto x) {
    if (!x) throw overflow_error("valoración de cero");
    if (N(x)) return __builtin_ctzll(N(x));
    return 64+__builtin_ctzll(N(x >> 64));
}

// Si el tramo tiene ocho o más coincidencias la fase es única.
struct Indice {
    array<int,256> valor{};
    Indice() {
        for (int x=0; x<256; ++x) {
            for (int g : fases) {
                int l = ceros(x+g);
                if (l >= 8) {
                    valor[x] = -g;
                    break;
                }
                valor[x] = max(valor[x],l);
            }
        }
    }
    int largo(Alto x) const {
        int v = valor[x%256];
        return v < 0 ? ceros(x+(-v)) : v;
    }
} const indice;

struct Camino {
    int baja = 0, llega = 0;
    vector<Alto> valores;
    vector<int> peso, largos;
    Camino(int limite) : valores(limite+1), peso(limite+1), largos(limite) {}
    void leer(N a, int k, int limite) {
        Alto x = a;
        valores[0] = x;
        baja = 0;
        llega = 0;
        for (int i=0; i<limite; ++i) {
            if (x > (~Alto(0)-1)/3) throw overflow_error("se requieren más de 128 bits");
            largos[i] = indice.largo(x);
            peso[i+1] = peso[i]+(x%2);
            x = x%2 ? (3*x+1)/2 : x/2;
            valores[i+1] = x;
            if (x<a && !baja) baja = i+1;
            if (x==1 && !llega) llega = i+1;
            if (llega && i+1>=2*k) return;
        }
        throw runtime_error("sin primer 1 o reloj insuficiente para " + to_string(a));
    }
};

struct Registro {
    N cantidad=0, suma_k=0, suma_reunion=0, desnivel=0, baja_k=0, termina_2k=0;
    N suma_baja=0, suma_llega=0, max_llega=0, t_max=0;
    N pasos=0, impares=0, tramos=0, suma_larga=0, maxima=0;
    N ventanas6=0, copias6=0, union6=0, ventanas12=0, copias12=0, union12=0;
    void acumular(const Camino &c, int k, N t, int reunion, int g, int ventana) {
        ++cantidad;
        suma_k += k;
        suma_reunion += reunion;
        desnivel += g;
        baja_k += (c.baja<=k);
        termina_2k += (c.llega<=2*k);
        suma_baja += c.baja;
        suma_llega += c.llega;
        if (N(c.llega)>max_llega) {
            t_max = t;
            max_llega = c.llega;
        }
        int a = ventana == 1 ? k : 0;
        int b = ventana == 2 ? c.llega : a+k;
        pasos += b-a;
        impares += c.peso[b]-c.peso[a];
        ventanas6 += max(0,b-a-5);
        ventanas12 += max(0,b-a-11);
        int sig=a, fin6=a, fin12=a, mayor=0;
        for (int i=a; i<b; ++i) {
            int l = min(c.largos[i],b-i);
            mayor = max(mayor,l);
            if (i==sig) {
                ++tramos;
                sig += l;
            }
            if (l>=6) {
                ++copias6;
                union6 += max(0,i+l-max(i,fin6));
                fin6 = max(fin6,i+l);
            }
            if (l>=12) {
                ++copias12;
                union12 += max(0,i+l-max(i,fin12));
                fin12 = max(fin12,i+l);
            }
        }
        if (sig!=b) throw logic_error("tramo inconsistente");
        suma_larga += mayor;
        maxima = max(maxima,N(mayor));
    }
    void fila(int familia, int bits, int grupo, int lado, int ventana, int B) const {
        cout << parejas[familia] << ',' << bits << ',' << B << ',' << grupos[grupo] << ','
             << lado << ',' << ventanas[ventana] << ',' << cantidad << ',' << suma_k << ','
             << suma_reunion << ',' << desnivel << ',' << baja_k << ',' << termina_2k << ','
             << suma_baja << ',' << suma_llega << ',' << max_llega << ',' << t_max << ','
             << pasos << ',' << impares << ',' << tramos << ',' << suma_larga << ',' << maxima
             << ',' << ventanas6 << ',' << copias6 << ',' << union6 << ',' << ventanas12 << ','
             << copias12 << ',' << union12 << '\n';
    }
};

void ensayo(int familia, int bits, int B, int limite) {
    Registro datos[4][2][3]{};
    Camino izq(limite), der(limite);
    for (N t=N(1)<<bits; t<N(2)<<bits; ++t) {
        N x = familia==3 ? 589824*t+212382 : familia==2 ? 96*t+74 : t;
        N y = familia<2 ? 3*x+(familia==0 ? 2 : 26) : x+1;
        int k = 63-__builtin_clzll(x);
        izq.leer(x,k,limite);
        der.leer(y,k,limite);
        int g = abs(izq.peso[k]-der.peso[k]-int(familia<2));
        int reunion = 0, grupo = g>B ? 3 : 2;
        if (izq.valores[k]==der.valores[k]) {
            if (g) throw logic_error("reunión con distinto nivel");
            reunion = 1;
            while (izq.valores[reunion]!=der.valores[reunion]) ++reunion;
            grupo = 2*reunion<=k ? 0 : 1;
        }
        for (int ventana=0; ventana<3; ++ventana) {
            datos[grupo][0][ventana].acumular(izq,k,t,reunion,g,ventana);
            datos[grupo][1][ventana].acumular(der,k,t,reunion,g,ventana);
        }
    }
    for (int grupo=0; grupo<4; ++grupo) {
        for (int lado=0; lado<2; ++lado) {
            for (int ventana=0; ventana<3; ++ventana)
                datos[grupo][lado][ventana].fila(familia,bits,grupo,lado,ventana,B);
        }
    }
}

int main(int argc, char** argv) {
    if (argc<4) throw invalid_argument("uso: salon B limite_T bits_t [bits_t ...]");
    int B = stoi(argv[1]), limite = stoi(argv[2]);
    if (B<0 || limite<1 || limite>1000000) throw invalid_argument("parámetros fuera del ensayo");
    cout << "familia,bits_t,B,grupo,lado,ventana,casos,suma_K,suma_reunion,suma_desnivel,"
            "baja_K,llega_2K,suma_baja,suma_llega,max_llega,t_max,pasos,impares,tramos,"
            "suma_larga,maxima,ventanas6,copias6,union6,ventanas12,copias12,union12\n";
    for (int i=3; i<argc; ++i) {
        int bits = stoi(argv[i]);
        if (bits<5 || bits>35) throw invalid_argument("bits_t fuera de 5 a 35");
        for (int f=0; f<4; ++f) ensayo(f,bits,B,limite);
    }
}
