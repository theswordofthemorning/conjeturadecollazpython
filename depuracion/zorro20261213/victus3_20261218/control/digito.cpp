// Contraste por trie ternario de visitantes. Se propagan los valores físicos
// y los bits de presencia. No usa las tablas compartidas de exceso.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using N=uint64_t;
constexpr N M=9*65536;
constexpr int maximo=24;
using Cuenta=array<N,maximo+1>;
struct Camino {
    N x;
    int d;
    int sitio;
};
struct Nodo {
    vector<Camino> caminos;
    // 0 centro, 1 derecho
    N m[2]{};
    void vaciar() {
        caminos.clear();
        m[0]=m[1]=0;
    }
};
N paso(N x) {
    assert(0<x && x<(UINT64_MAX-1)/3);
    return x%2 ? (3*x+1)/2 : x/2;
}
N iterar(int j,N x) {
    while (j-->0) x=paso(x);
    return x;
}

struct Ensayo {
    int tope,extra=0;
    N a,y;
    Cuenta tres{1},centros{},uniones{},minimo{},dobles{},testigo{},tdoble{};
    array<array<Nodo,3>,maximo+1> capa;
    vector<uint32_t> pendientes;

    Ensayo(int r,int q):tope(q),a(N(r)),y(iterar(16,a)) {
        for (int k=1;k<=tope;++k) tres[k]=3*tres[k-1];
        while ((N(1)<<(16+tope+extra+1))<M*tres[tope]) ++extra;
        assert(y%3==2 && y/3<a && iterar(16,a+M)==y+1594323);
        if (r==212383) pendientes.resize(tres[14],uint32_t(tres[tope-14]));
        minimo.fill(tres[tope]);
        dobles.fill(tres[tope]);
    }

    void hasta_cero(N x,int d,int e,int s) {
        if (d+e>16+extra) return;
        assert(x>0 && x<=(N(1)<<d)*tres[e]);
        if ((N(1)<<d)*tres[e]<=M) assert(x>=a);
        if (e==0) {
            capa[0][0].caminos.push_back({x,d,s});
            return;
        }
        if (x%3==2) hasta_cero((2*x-1)/3,d+1,e-1,s);
        hasta_cero(2*x,d+1,e,s);
    }

    void trit(int q,N t,const Nodo& actual,bool marcado) {
        // Entramos justo en la última inversión impar del dígito q.
        if (actual.m[0]) ++centros[q];
        if (!marcado && (actual.m[0] || actual.m[1])) {
            ++uniones[q];
            if (minimo[q]>t) {
                minimo[q]=t;
                testigo[q]=actual.m[0] ? actual.m[0] : actual.m[1];
            }
            if (!actual.m[0] && dobles[q]>t) {
                dobles[q]=t;
                tdoble[q]=actual.m[1];
            }
            if (!pendientes.empty()) {
                if (q<=14) {
                    for (N b=t;b<tres[14];b+=tres[q]) pendientes[b]=0;
                } else {
                    auto& u=pendientes[t%tres[14]];
                    assert(u>=tres[tope-q]);
                    u-=uint32_t(tres[tope-q]);
                }
            }
            marcado=true;
        }
        if (actual.m[0] || q==tope || actual.caminos.empty()) return;
        auto &hijos=capa[q+1];
        for (auto &b:hijos) b.vaciar();
        const N limite=M*tres[q+1];
        for (auto [x,d,s]:actual.caminos) {
            if (marcado && s==1) continue;
            // Una única cifra b de t da divisibilidad. Dos recorridos de
            // las inversiones, primero uno y después cero pares previos.
            for (int h0=2;h0>=1;--h0) {
                N z=(N(1)<<(d+h0));
                int l=d+h0;
                if (l>16+extra+q+1) continue;
                N b=0;
                N u=x<<h0;
                while (u%3!=1) {
                    ++b;
                    u+=z;
                }
                assert(b<=2);
                auto &h=hijos[b];
                u=(u-1)/3;
                if (z<=limite) {
                    assert(u>0 && u<a+M*(t+b*tres[q]));
                    if (!h.m[s] || u<h.m[s]) h.m[s]=u;
                    continue;
                }
                if (q+1==tope || h.m[0] || h.m[s]) continue;
                // Otro par de divisiones pares antes del impar multiplica
                // por cuatro y añade uno al valor obtenido.
                for (;l<=16+extra+q+1;l+=2) {
                    h.caminos.push_back({u,l,s});
                    u=4*u+1;
                }
            }
        }
        for (N b=0;b<3;++b) {
            auto &h=hijos[b];
            if (!h.caminos.empty() || h.m[0] || h.m[1]) trit(q+1,t+b*tres[q],h,marcado);
        }
    }

    void correr(ostream& salida,ostream& pruebas) {
        hasta_cero(y,0,13,0);
        hasta_cero(3*y+2,0,14,1);
        trit(0,0,capa[0][0],false);
        for (int q=0;q<=tope;++q) {
            N nuevos=uniones[q];
            if (q>0) {
                centros[q]+=3*centros[q-1];
                uniones[q]+=3*uniones[q-1];
            }
            salida<<a<<','<<q<<','<<centros[q]<<','<<uniones[q]-centros[q]<<','
                  <<tres[q]-uniones[q]<<','<<nuevos<<',';
            if (q>9 && nuevos) salida<<minimo[q];
            salida<<'\n';
            for (int lado=0;lado<2;++lado) {
                N t=lado ? dobles[q] : minimo[q];
                if (t==tres[tope]) continue;
                N m=lado ? tdoble[q] : testigo[q];
                N n=a+M*t;
                int j=0;
                while ((N(1)<<(j+1))<M*tres[q]) ++j;
                N z=iterar(16,n),v=iterar(j,m);
                assert(0<m && m<n && (v==z || v==3*z+2) && (!lado || v!=z));
                if (lado && t==minimo[q]) continue;
                pruebas<<a<<','<<q<<','<<(v==z ? 0 : 1)<<','<<t<<','<<n<<','<<m<<','<<j<<','<<v<<'\n';
            }
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    int q=stoi(argv[1]), cantidad=stoi(argv[2]);
    if (q<14 || q>maximo || cantidad<1 || cantidad>10) return 2;
    // Lista anterior a la ampliación, en DIEZ_PADRES.md.
    const int padres[]={212383,68347,142075,355483,429211,119899,188443,193627,424603,325567};
    ofstream pruebas(argv[3]);
    pruebas<<"a,q,lado,t,n,m,j,sitio\n";
    for (int i=0;i<cantidad;++i) {
        Ensayo e(padres[i],q);
        e.correr(cout,pruebas);
        if (!i) {
            ofstream p(argv[4],ios::binary);
            for (uint32_t x:e.pendientes) {
                p.put(char(x%256));
                p.put(char((x/256)%256));
                p.put(char((x/65536)%256));
                p.put(char(x/16777216));
            }
            assert(p);
        }
        cout.flush();
        pruebas.flush();
        cerr<<"Terminado "<<padres[i]<<'\n';
    }
}
