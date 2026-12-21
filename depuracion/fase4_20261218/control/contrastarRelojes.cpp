// Para cada fecha comparar dos órdenes por recorrido hacia adelante.
// La condición de precio se consulta en una copia alta de su período.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using N = std::uint64_t;
using namespace std;
constexpr unsigned INFINITO=8192;

N avanzar(N y) {
    if (y%2==0) return y/2;
    if (y>(numeric_limits<N>::max()-1)/3) throw overflow_error("3y+1");
    return (3*y+1)/2;
}
N sitio(N y,unsigned pasos) {
    for (unsigned j=0;j<pasos;++j) y=avanzar(y);
    return y;
}
struct consulta {
    unsigned l,n,u,k;
    N m,x;
    vector<unsigned> fecha;
    vector<bool> aceptada;
    N inicio() const { return (k+1)*m; }
    N fin() const { return (k+2)*m; }
    void escribir() const {
        unsigned a=0,s=0,sl=0,sc=0,i=0,f=0,g=0;
        for (N y=x;y<x+x;++y) {
            auto d=fecha[y-x];
            if (d==INFINITO) ++s;
            if (aceptada[y%m]) {
                ++a;
                if (d==INFINITO) continue;
                if (d<=k) ++sc;
                else if (d<=l) ++i;
                else {
                    N z=sitio(y,n);
                    unsigned t=n;
                    for (;t<l && avanzar(z)>=x;++t) z=avanzar(z);
                    if (t==l) ++g;
                    else ++f;
                }
            } else if (d==INFINITO) ++sl;
        }
        cout<<l<<','<<n<<','<<u<<','<<k<<','<<m<<','<<a<<','<<s<<','<<sl
            <<','<<sc<<','<<i<<','<<f<<','<<g<<'\n';
    }
};

int main(int argc,char **argv) {
    if (argc!=2) throw invalid_argument("tope de L (0..18)");
    unsigned tope=stoul(argv[1]);
    if (tope>18) throw invalid_argument("tope de L > 18");
    vector<consulta> tablas;
    N final=0;
    for (unsigned l=0;l<=tope;++l) {
        for (unsigned n=0;n<=l;++n) {
            N x=1U<<l, m=1U<<n;
            unsigned k=l,u=0;
            while (m<=x/3) {++u; m*=3;}
            while ((1U<<k)>m) --k;
            tablas.push_back({l,n,u,k,m,x,vector<unsigned>(x),vector<bool>(m)});
            final=max({final,x+x,tablas.back().fin()});
        }
    }
    unordered_map<N,unsigned> previos;
    previos.reserve(3*final);
    auto visita=[&](N y,unsigned n) {
        auto it=previos.find(sitio(y,n));
        return it==previos.end()?INFINITO:it->second;
    };
    for (N y=1;y<final;++y) {
        for (auto &c:tablas) {
            if (c.x<=y && y<c.x*2) c.fecha[y-c.x]=visita(y,c.n);
            if (c.inicio()<=y && y<c.fin()) c.aceptada[y%c.m]=visita(y,c.n)>c.k;
        }
        N z=y;
        unsigned d=0;
        do {
            if (d>=INFINITO) throw runtime_error("Falta volver");
            auto h=previos.emplace(z,d);
            if (!h.second) h.first->second=min(h.first->second,d);
            ++d;
            z=avanzar(z);
        } while (z>=y && z!=1);
    }
    cout<<"L,n,u,k,periodo,abiertas,sin_cita,solo_libre,solo_corta,intermedia,"
          "larga_final,larga_sigue\n";
    for (const auto &c:tablas) c.escribir();
}
