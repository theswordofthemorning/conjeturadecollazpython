// Segundo método. Levanta una entrada física de cada casilla y prueba los
// candidatos por sus propios bits bajos, con bloques de hasta doce pasos.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using Natural=std::uint64_t;
using Doble=__uint128_t;

struct Salto {
    int salida, factor, impares;
};
constexpr int BITS=12;
array<Salto,1<<BITS> tabla;

struct Casilla {
    struct Tramo { int d,w,gana,l,inicio; Natural z,hi,lo; };
    int padre=0, anterior=0;
    vector<Tramo> lista;
    array<vector<Natural>,15> visitas{};
};

bool prueba(Doble y, int w, int total) {
    int j=0, tope=total-334;
    while (j+BITS<=tope) {
        auto [h,g,p]=tabla[int(y)&((1<<BITS)-1)];
        if (p>w) break;
        y=(y>>BITS)*g+h;
        j+=BITS;
        w-=p;
    }
    while (w>0 || !(y&1)) {
        if (j==tope) return false;
        if (y&1) {
            w--;
            y=3*y+1;
        }
        y>>=1;
        j++;
    }
    // 2^(total-j) (V+2)/3^197 - T^j y es la diferencia buscada.
    // Su módulo la distingue del signo opuesto por la cota de la nota.
    assert(j<=68);
    Doble m=(-y)&((Doble(1)<<(120-j))-1);
    if (!m || m>=(Doble(1)<<50)) return false;
    int e=total-j-197;
    int k=197;
    while (e>=0 && k>=0 && e+k>0 && m>2) {
        if (m%2==1) {
            if (m==5 || m==17) return false;
            assert((m>>126)==0);
            m=(3*m-1)>>1;
            k--;
        } else {
            int b=Natural(m) ? __builtin_ctzll(Natural(m)) : 64+__builtin_ctzll(Natural(m>>64));
            if ((m>>b)==1) --b;
            m>>=b;
            e-=b;
        }
    }
    return e==0 && k==0 && m==2;
}

void recorre(Casilla& fila) {
    for (auto t:fila.lista) {
        Doble base=(Doble(t.hi)<<64)+t.lo;
        for (int i=t.inicio; i<=t.l; i+=2) {
            if (!prueba((base-i)&((Doble(1)<<120)-1),t.w-197,t.d)) continue;
            if (t.gana) {
                fila.anterior=t.d;
                return;
            }
            assert(t.z>Natural(i));
            fila.visitas[t.d-388].push_back(t.z-i);
        }
    }
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    for (int i=0; i<(1<<BITS); ++i) {
        int v=i,g=1,w=0;
        for (int j=0; j<BITS; j++) {
            if (v&1) {
                v=3*v+1;
                g*=3;
                w++;
            }
            v/=2;
        }
        tabla[i]={v,g,w};
    }
    ofstream detalle(argv[1]);
    vector<Casilla> filas;
    int r;
    while (cin>>r) {
        Casilla f;
        f.padre=r;
        Casilla::Tramo t;
        while (cin>>t.d && t.d>0) {
            cin>>t.w>>t.gana>>t.l>>t.inicio>>t.z>>t.hi>>t.lo;
            assert(cin);
            f.lista.push_back(t);
        }
        assert(!f.lista.empty());
        filas.push_back(move(f));
    }
    assert(!filas.empty());
    #pragma omp parallel for schedule(dynamic,8)
    for (size_t i=0; i<filas.size(); i++) recorre(filas[i]);
    cout<<"r,antes";
    for (int j=4; j<15; j++) cout<<",q"<<j;
    cout<<'\n';
    for (auto& f:filas) {
        cout<<f.padre<<','<<f.anterior;
        for (int j=4; j<15; j++) {
            cout<<','<<f.visitas[j].size();
            sort(f.visitas[j].begin(),f.visitas[j].end());
            for (Natural z:f.visitas[j]) detalle<<f.padre<<' '<<j<<' '<<z<<'\n';
        }
        cout<<'\n';
    }
    if (!detalle) return 1;
}
