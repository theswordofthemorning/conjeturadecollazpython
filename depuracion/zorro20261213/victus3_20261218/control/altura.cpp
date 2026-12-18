// Intervalos enteros para el factor inicial de las cribas de D impares.
// Ver FACTORES.md. Se conservan simultáneamente todos los estados ternarios.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Entero = uint64_t;
using Grande = __uint128_t;

constexpr unsigned bits = 50;
constexpr Entero unidad = Entero(1) << bits;
constexpr Entero alfa = 710363750770343ULL;  // piso de unidad * log_3(2)

struct Cota {
    Entero inf, sup;
};

struct Precio {
    unsigned impares = 0, pasos = 0;
    Entero numerador = 1;
};

struct Estado {
    int c, par, impar;
    Precio precio;
    int minimo;
};

void recorrer(Entero z, unsigned d, unsigned limite, unsigned impares,
              unsigned pasos, Entero num, Precio &mejor) {
    if ((num << mejor.pasos) > (mejor.numerador << pasos))
        mejor = {impares, pasos, num};
    if (pasos == limite || impares == d)
        return;
    recorrer(2*z, d, limite, impares, pasos+1, num, mejor);
    if (z%3 == 2)
        recorrer((2*z-1)/3, d, limite, impares+1, pasos+1, num*3, mejor);
}

vector<Estado> preparar(unsigned d) {
    int modulo = 1;
    for (unsigned i=0; i<d; ++i) modulo *= 3;
    vector<int> posicion(modulo,-1);
    vector<Estado> estados;
    unsigned limite=0;
    while ((1 << (limite+1)) < modulo) ++limite;
    for (int c=0; c<modulo; ++c) {
        if (d && c%3==0) continue;
        posicion[c]=int(estados.size());
        Precio maximo;
        recorrer(c, d, limite, 0, 0, 1, maximo);
        estados.push_back({c,0,0,maximo,0});
    }
    for (Estado &e: estados) {
        auto mitad=[modulo](int n) { return ((n+(n%2)*modulo)/2)%modulo; };
        e.par=posicion[mitad(e.c)];
        e.impar=posicion[mitad(3*e.c+1)];
        assert(e.par>=0 && e.impar>=0);
    }
    return estados;
}

Cota extremo(Entero altura, unsigned j, unsigned d) {
    // altura = w*unidad - j*alfa. El error de la altura no supera j unidades.
    Entero coste = j+d*(unidad-alfa);
    return {altura > coste ? altura-coste : 0, altura+alfa+1};
}

Cota combinar(Cota par, Cota impar) {
    Grande a = Grande(unidad-alfa-1)*par.inf + Grande(alfa)*impar.inf;
    Grande b = Grande(unidad-alfa)*par.sup + Grande(alfa+1)*impar.sup;
    return {Entero(a >> bits), Entero((b+unidad-1) >> bits)};
}

void calcular(unsigned plazo, unsigned techo, unsigned d) {
    auto estados=preparar(d);
    int n=int(estados.size());
    vector<int> corte(plazo+1);
    for (unsigned j=1; j<=plazo; ++j) {
        Grande x=Grande(j)*alfa;
        if ((x >> bits) != ((x+j) >> bits))
            throw runtime_error("Falta precisión para situar el peso mínimo");
        corte[j]=1+int(x >> bits);
    }
    // Fila 0 reservada para la caída. La última es el primer cruce del techo.
    vector<Cota> fila((techo+2)*n), despues(fila.size());
    for (unsigned j=plazo; j>=16; --j) {
        for (Estado &e: estados)
            e.minimo = e.precio.impares + corte[j-e.precio.pasos] - corte[j];
        int avance=j==plazo ? 0 : corte[j+1]-corte[j];
        Entero base=Entero(Grande(corte[j])*unidad-Grande(j)*alfa);
        for (unsigned h=0; h<=techo; ++h) {
            int a=(int(h)+1)*n;
            int b=a-avance*n;
            Cota final=extremo(base+h*unidad,j,d);
            for (int k=0;k<n;++k) {
                const Estado &e=estados[k];
                if (int(h)<e.minimo)
                    fila[a+k]={0,0};
                else if (j==plazo || h==techo)
                    fila[a+k]=final;
                else
                    fila[a+k]=combinar(despues[b+e.par],despues[b+n+e.impar]);
            }
        }
        despues.swap(fila);
    }
    for (int w=11; w<=16; ++w) {
        for (int k=0;k<n;++k) {
            auto v=despues[(w-corte[16]+1)*n+k];
            assert(v.inf<=v.sup && v.sup<8*unidad);
            cout << plazo << ',' << techo << ',' << d << ',' << w << ','
                 << estados[k].c << ',' << v.inf << ',' << v.sup << '\n';
        }
    }
}

int main(int argc,char **argv) {
    if (argc<4) {
        cerr << "Uso altura PLAZO TECHO D [D ...]\n";
        return 2;
    }
    unsigned long plazo=stoul(argv[1]), techo=stoul(argv[2]);
    if (plazo<16 || plazo>2000000 || techo<8 || techo>2048) return 2;
    cout << "plazo,techo,d,w,c,inf,sup\n";
    for (int i=3;i<argc;++i) {
        unsigned long d=stoul(argv[i]);
        if (d>8) return 2;
        calcular(unsigned(plazo),unsigned(techo),unsigned(d));
    }
}
