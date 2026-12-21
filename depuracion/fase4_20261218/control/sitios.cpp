// Contraste de pesoInicial.cpp sin su árbol de signos ni su generación de precios.
// Para cada c se recorren las 65536 terminaciones de X=c+729*i y ambos signos finales.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Entero=uint64_t;
using Grande=unsigned __int128;
constexpr int B=14, L=25, T=16;
Entero modulos[42]={1};

struct Par {
    uint8_t a=0,l=0;
    bool supera(Par y) const {
        return (Grande(modulos[a])<<y.l)>(Grande(modulos[y.a])<<l);
    }
};
struct Opcion {
    uint32_t arriba;
    Par p;
};
struct Consulta {
    vector<Par> facil[B+1];
    vector<vector<Opcion>> otros;
    uint8_t minimo[T+1][24][26]{};

    Consulta() {
        for (int i=1;i<=40;++i) modulos[i]=modulos[i-1]*3;
        for (int a=0;a<=B;++a) facil[a].resize(modulos[a]);
        otros.resize(modulos[B]);
        for (int h=0;h<=T;++h)
            for (int a=0;a<=23;++a)
                for (int l=a;l<=L;++l) {
                    int w=0;
                    while ((Grande(modulos[w])<<l)<(Grande(modulos[a])<<(30+h))) {
                        ++w;
                        assert(w<=40);
                    }
                    minimo[h][a][l]=w;
                }
        // Enumerar incluso palabras con prefijos que pierden altura.
        // Su parte independiente C se calcula antes de dividir por 2^l.
        for (int l=1;l<=L;++l) {
            for (unsigned bits=1;bits<(1u<<l);++bits) {
                int a=__builtin_popcount(bits);
                if (a>23 || modulos[a]<=(1u<<l)) continue;
                Entero C=0;
                for (unsigned u=bits;u;u&=u-1) C=3*C+(u&-u);
                Entero m=modulos[a], r=C%m;
                for (int i=0;i<l;++i) r=(r+(r&1)*m)/2;
                Par p{uint8_t(a),uint8_t(l)};
                if (a<=B) {
                    if (p.supera(facil[a][r])) facil[a][r]=p;
                } else {
                    otros[r%modulos[B]].push_back({uint32_t(r/modulos[B]),p});
                }
            }
        }
        for (int a=1;a<=B;++a)
            for (Entero i=0;i<modulos[a];++i) {
                Par y=facil[a-1][i%modulos[a-1]];
                if (y.supera(facil[a][i])) facil[a][i]=y;
            }
    }

    int exigir(int h,Entero X,int d) const {
        assert(5<=d && d<=23);
        int n=min(d,B);
        Entero r=X%modulos[n];
        Par y=facil[n][r];
        int v=minimo[h][y.a][y.l];
        if (d>B) {
            Entero arriba=X/modulos[B];
            for (const auto &op:otros[r]) {
                int a=op.p.a;
                if (a<=d && arriba%modulos[a-B]==op.arriba)
                    v=max(v,int(minimo[h][a][op.p.l]));
            }
        }
        return v;
    }
};

#ifndef SOLO_CONSULTA
struct Sitio {
    int marca;
    int requiere[2];
};
static Sitio memoria[T+1][1<<T];

int main(int argc,char **argv) {
    if (argc!=2 && argc!=3) return 1;
    ofstream dist;
    if (argc==3) {
        dist.open(argv[2]);
        dist.exceptions(ios::badbit|ios::failbit);
        dist<<"c,s,w,delta,z,final,cantidad\n";
    }
    Consulta precio;
    ofstream f(argv[1]);
    f.exceptions(ios::badbit|ios::failbit);
    f<<"c,s";
    for (int k=19;k<=30;++k) f<<",w"<<k;
    f<<"\n";
    for (int c=0;c<729;++c) if (c%3) {
        int aprobadas[2][31]{}, total[2]{};
        int fin[2][17][2][2][31]{};
        for (unsigned i=0;i<(1u<<T);++i) {
            Entero x=c+729*i;
            int impares=0;
            int bits[T];
            for (int h=0;h<=T;++h) {
                // El precio depende solo de las h paridades anteriores.
                // El bit físico del propio sitio se toma del entero en cada vuelta.
                if (i<(1u<<h)) {
                    int d=6+impares;
                    auto &a=memoria[h][i];
                    a.marca=int(x%3);
                    int piso=precio.exigir(h,x,d);
                    a.requiere[0]=max(piso,1+precio.exigir(h,x/3,d-1))-impares;
                    a.requiere[1]=max(piso,precio.exigir(h,3*x+x%3,d+1)-1)-impares;
                }
                if (h==T) break;
                bits[h]=x%2;
                impares+=bits[h];
                x=(bits[h]?3*x+1:x)/2;
            }
            for (int s:{0,1}) {
                int ultimo=s;
                int piso=19;
                for (int h=T;h>=0;--h) {
                    auto &a=memoria[h][i% (1u<<h)];
                    if (h<T && a.marca==1) s=bits[h];
                    piso=max(piso,a.requiere[s]);
                }
                ++total[s];
                for (int w=piso;w<=30;++w) {
                    ++aprobadas[s][w];
                    if (argc==3) ++fin[s][impares][x%3-1][ultimo][w];
                }
            }
        }
        for (int s:{0,1}) {
            assert(total[s]==1<<T);
            if (argc==3) {
                for (int b=0;b<=16;++b) for (int z:{0,1}) for (int u:{0,1}) for (int w=19;w<=30;++w) {
                    int k=fin[s][b][z][u][w];
                    if (k>0) dist<<c<<','<<s<<','<<w<<','<<b<<','<<z<<','<<u<<','<<k<<'\n';
                }
            }
            f<<c<<','<<s;
            for (int w=19;w<=30;++w) f<<','<<aprobadas[s][w];
            f<<"\n";
        }
    }
}
#endif
