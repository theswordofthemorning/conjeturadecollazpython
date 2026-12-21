// Codex B. Enumeración directa de centros al completar el impar W+h+u.
// Se leen entradas verificadas por CodexBEntradas.py. No se tocan los datos fuente.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <vector>

namespace CodexBCentros {
using namespace std;
using Entero=mpz_class;
using N=unsigned long;
constexpr int bits=13;
constexpr int periodo=1<<bits;
constexpr int mascara=periodo-1;
constexpr int maximo=1100;
array<Entero,maximo+1> tres;
struct Bloque {N a,b; int w;};
array<Bloque,periodo> tabla;

void iniciar() {
    tres[0]=1;
    for(int i=1;i<=maximo;++i)tres[i]=tres[i-1]*3;
    for(int v=0;v<periodo;++v) {
        N b=v,a=1;
        int w=0;
        for(int j=0;j<bits;++j) {
            if(b&1){a*=3; b=3*b+1; ++w;}
            b>>=1;
        }
        tabla[v]={a,b,w};
    }
}

struct Datos {
    string tipo;
    int id,b,j,w;
    Entero nodo,x,z;
    int u() const {return b+2;}
    int s0() const {return mpz_sizeinbase(tres[u()].get_mpz_t(),2);}
};

bool centro(const Entero &y,int d,int p,const Entero &arriba,const vector<int> &piso) {
    Entero t=y;
    int w=0,i=0;
    while(i+bits<=d) {
        auto [a,c,v]=tabla[t.get_ui()&mascara];
        w+=v;
        i+=bits;
        if(w<piso[i])return false;
        t>>=bits;
        t*=a;
        t+=c;
    }
    for(;i<d;++i) {
        if(mpz_odd_p(t.get_mpz_t())) {
            t*=3;
            ++t;
            ++w;
        }
        t>>=1;
    }
    if(w<p)return false;
    int h=w-p;
    Entero m=tres[h]*arriba-t;
    if(m<1||m>(Entero(1)<<h))return false;
    // Asegurar el filtro en cada índice, incluidos los interiores de los bloques.
    Entero r=y;
    int peso=0;
    for(int k=1;k<=d;++k) {
        if(mpz_odd_p(r.get_mpz_t())) {
            r*=3;
            ++r;
            ++peso;
        }
        r>>=1;
        if(peso<piso[k])return false;
    }
    assert(peso==w&&r==t);
    return true;
}

pair<N,N> cuenta(const Datos &f,int s) {
    int d=f.j+s,p=f.w+f.u();
    assert(d<maximo&&0<s&&s<48&&0<p&&p<maximo);
    const N den=tres[f.u()].get_ui();
    const N num=N(1)<<s;
    assert(den<num);
    // Coste lambda=num/den. Ventana ampliada uniforme para todas las bandas.
    N ancho=N(d+7)*num/(5*den);
    Entero arriba=f.z+1;
    Entero q=(arriba<<d)/tres[p];
    Entero bajo=q-ancho;
    if(bajo<1)bajo=1;
    vector<int> piso(d+1);
    int minimo=0;
    for(int i=1;i<=d;++i) {
        while((tres[minimo]<<s)<(tres[f.u()]<<i))++minimo;
        piso[i]=minimo;
    }
    assert(piso[d]<=p);
    N cantidad=0;
    if(mpz_even_p(q.get_mpz_t()))--q;
    for(;q>=bajo;q-=2) {
        if(centro(q,d,p,arriba,piso))++cantidad;
    }
    return {cantidad,ancho};
}
}

int main(int argc,char** argv) {
    using namespace CodexBCentros;
    static_assert(sizeof(N)>=8);
    assert(argc==4);
    int hilos=stoi(argv[1]),niveles=stoi(argv[2]);
    assert(1<=hilos&&hilos<=10&&1<=niveles&&niveles<=16);
    iniciar();
    vector<Datos> filas;
    ifstream a(argv[3]);
    Datos f;
    while(a>>f.tipo>>f.id>>f.b>>f.nodo>>f.x>>f.j>>f.z>>f.w) {
        assert(0<=f.b&&f.b<=14&&f.x>0&&f.z>0);
        assert(f.j>0&&f.j<=850&&f.w<=f.j&&f.w>0);
        assert(tres[f.w]>(Entero(1)<<f.j));
        filas.push_back(f);
    }
    assert(a.eof()&&!filas.empty());
    vector<vector<N>> salida(filas.size(),vector<N>(niveles));
    #pragma omp parallel for schedule(dynamic,1) num_threads(hilos)
    for(int i=0;i<int(filas.size());++i) {
        auto &r=filas[i];
        for(int k=0;k<niveles;++k) {
            salida[i][k]=cuenta(r,r.s0()+k).first;
        }
    }
    cout<<"tipo,id,b,nodo,j,w,s0";
    for(int i=0;i<niveles;++i)cout<<",a"<<i;
    cout<<'\n';
    for(size_t i=0;i<filas.size();++i) {
        auto &r=filas[i];
        cout<<r.tipo<<','<<r.id<<','<<r.b<<','<<r.nodo<<','<<r.j<<','<<r.w<<','<<r.s0();
        for(N n:salida[i])cout<<','<<n;
        cout<<'\n';
    }
}
