// Enumerar tramos completos por origen. Clasificar sus destinos por
// distancia a la primera caída. Para los menores guardar sólo la fecha.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;
using N = unsigned long long;

static N salto(N v) {
    if (v%2==0) return v>>1;
    if (v>(numeric_limits<N>::max()-1)/3) throw overflow_error("3v+1");
    return v+(v>>1)+1;
}

struct ventana {
    unsigned l;
    N x,c;
    unsigned sin=0,ninguna=0,largas=0,finales=0,fuera=0;
    void resumir() const {
        unsigned candidatos=0, posibles=0;
        unordered_set<N> semillas,ultimos,lentos;
        if (x==1) {
            // Órbita periódica 1,2 con L=0 y extremo superior excluido.
            candidatos=1;
            semillas.insert(1);
            lentos.insert(1);
            if (c==3) lentos.insert(2);
            posibles=c-1;
        } else {
            for (N y=1;y<c*x;++y) {
                vector<N> trayecto={y};
                N z=y;
                while ((z=salto(z))>=x) {
                    if (trayecto.size()>=8192) throw runtime_error("no hay salida");
                    trayecto.push_back(z);
                }
                if (trayecto.size()<=l) continue;
                if (y>=x) ++posibles;
                if (y>=2*x) continue;
                ++candidatos;
                semillas.insert(trayecto[l]);
                for (unsigned d=l;d<trayecto.size();++d) {
                    N v=trayecto[d];
                    if (v>=c*x) continue;
                    auto &conjunto=d+l<trayecto.size()?lentos:ultimos;
                    conjunto.insert(v);
                }
            }
        }
        for (auto v:ultimos) assert(!lentos.count(v));
        assert(ultimos.size()<=l*semillas.size());
        cout<<l<<','<<x<<','<<c<<','<<candidatos<<','<<semillas.size()<<','
            <<ultimos.size()+lentos.size()<<','<<lentos.size()<<','<<ultimos.size()
            <<','<<posibles<<','<<sin<<','<<ninguna<<','<<largas<<','<<finales
            <<','<<fuera<<'\n';
    }
};

int main(int argc,char **argv) {
    if (argc!=2) throw invalid_argument("tope 0..20");
    unsigned tope=stoul(argv[1]);
    if (tope>20) throw invalid_argument("tope 0..20");
    vector<ventana> b;
    for (unsigned l=0;l<=tope;++l) {
        b.push_back({l,1ULL<<l,2});
        b.push_back({l,(2ULL<<l)-1,3});
    }
    unordered_map<N,unsigned> reloj;
    reloj.reserve(b.back().x*5);
    for (N x=1;x<2*b.back().x;++x) {
        for (auto &a:b) {
            if (x<a.x || x>=2*a.x) continue;
            N z=x;
            for (unsigned j=0;j<a.l;++j) z=salto(z);
            auto it=reloj.find(z);
            if (it==reloj.end()) ++a.ninguna;
            else if (it->second<=a.l) continue;
            else if (z>=a.c*a.x) ++a.fuera;
            else {
                unsigned j=0;
                while (j<a.l && (z=salto(z))>=a.x) ++j;
                if (j==a.l) ++a.largas;
                else ++a.finales;
            }
            ++a.sin;
        }
        N v=x;
        unsigned d=0;
        do {
            auto r=reloj.emplace(v,d);
            if (!r.second) r.first->second=min(d,r.first->second);
            if (++d>=8192) throw runtime_error("salida del origen");
            v=salto(v);
        } while (v>=x && v!=1);
    }
    cout<<"L,X,C,candidatos,imagenes,recorridos,largos,ultimos,posibles,"
          "sin_corta,sin_cita,tarde_larga,tarde_ultima,tarde_fuera\n";
    for (const auto &a:b) a.resumir();
}
