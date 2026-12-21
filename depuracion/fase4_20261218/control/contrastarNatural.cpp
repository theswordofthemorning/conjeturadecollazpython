// Enumeración hacia adelante desde todos los socios positivos.
// Guardar por separado mínimos de reloj y de peso. No se invierte T.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using entero = std::uint64_t;
using namespace std;

struct ficha {
    unsigned d=8192, p=8192;
};
struct lote {
    unsigned n,k,u;
    entero m,inicio,altos=0,abiertos=0,hueco=0,frontera=0,despues=0,libres=0;
};
static entero paso(entero v) {
    if (!(v&1)) return v/2;
    if (v>(numeric_limits<entero>::max()-1)/3)
        throw overflow_error("3x+1");
    return (3*v+1)/2;
}

int main(int argc, char **argv) {
    if (argc!=2) throw invalid_argument("tope binario del período (0..16)");
    unsigned tope=stoul(argv[1]);
    if (tope>16) throw invalid_argument("tope > 16");
    vector<lote> filas;
    entero final=0;
    for (unsigned n=0;n<=tope;++n) {
        unsigned u=0;
        for (entero m=1ULL<<n;m<(2ULL<<tope);m*=3,++u) {
            unsigned k=n;
            while ((1ULL<<k)<m) ++k;
            filas.push_back({n,k,u,m,m*(k+1)});
            final=max(final,m*(k+2));
        }
    }
    unordered_map<entero,ficha> minimos;
    minimos.reserve(4*final);
    for (entero x=1;x<final;++x) {
        for (auto &a:filas) {
            if (x<a.inicio || x>=a.inicio+a.m) continue;
            entero v=x, tr=1;
            unsigned w=0;
            bool alto=true;
            for (unsigned j=0;j<a.n;++j) {
                if (v&1) {++w; tr*=3;}
                v=paso(v);
                if (tr < (2ULL<<j)) alto=false;
            }
            auto it=minimos.find(v);
            ficha t=it==minimos.end()?ficha{}:it->second;
            if (!alto) {
                assert(t.d<=a.n);
                continue;
            }
            ++a.altos;
            if (t.p<=w+a.u) {
                assert(t.d<=a.k && (1ULL<<t.d)<=a.m);
                continue;
            }
            ++a.abiertos;
            if (t.d<=a.k) ++a.hueco;
            else if (t.d==a.k+1) ++a.frontera;
            else if (t.d<8192) ++a.despues;
            else ++a.libres;
        }
        // Al caer bajo x el resto ya está en la tabla por inducción.
        entero v=x;
        unsigned d=0,p=0;
        do {
            if (d>=8192) throw runtime_error("reloj fuera de rango");
            auto &t=minimos[v];
            t.d=min(t.d,d);
            t.p=min(t.p,p);
            p+=v&1;
            v=paso(v);
            ++d;
        } while (v>=x && !(x==1 && v==1));
    }
    cout<<"n,k,u,periodo,desde,altos,abiertos,hueco,frontera,despues,sin_cita\n";
    for (auto &a:filas) {
        cout<<a.n<<','<<a.k<<','<<a.u<<','<<a.m<<','<<a.inicio<<','<<a.altos
            <<','<<a.abiertos<<','<<a.hueco<<','<<a.frontera<<','<<a.despues
            <<','<<a.libres<<'\n';
    }
}
