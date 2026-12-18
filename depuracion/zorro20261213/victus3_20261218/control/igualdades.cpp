// Igualdad de todas las decisiones binarias de la criba a profundidad fija.
// Control independiente en clases.py para los cortes pequeños.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Largo=uint64_t;
constexpr int pesos=33, fechas=50, tope=13;
array<Largo,pesos> tres;
array<int,fechas> minimo;

struct Precio {
    int v=0, k=0;
};

struct Padre {
    int a, w, y;
};

vector<Padre> leer(const string &ruta) {
    ifstream flujo(ruta);
    int a, b, c, d, e;
    vector<Padre> padres;
    while (flujo >> a >> b >> c >> d >> e) {
        int y=a,w=0;
        for (int i=0; i<16; ++i) {
            if (y%2) {
                ++w;
                y=3*y+1;
            }
            y/=2;
        }
        assert(11<=w && w<=16 && y%3);
        padres.push_back({a,w,y});
    }
    assert(flujo.eof() && padres.size()==6800 && padres[2452].a==212383);
    return padres;
}

vector<Precio> ampliar(const vector<Precio> &previo, int d) {
    const int modulo=int(tres[d]);
    vector<Precio> tabla(modulo);
    for (int c=1;c<modulo;++c) {
        if (c%3==0) continue;
        Precio &r=tabla[c];
        for (int k=(c%3==2 ? 1:2); (Largo(1)<<k)<tres[d]; k+=2) {
            Largo z=(Largo(c)<<k)-1;
            assert(z%3==0);
            auto p=previo[(z/3)%tres[d-1]];
            if ((tres[1+p.v]<<r.k) > (tres[r.v]<<(k+p.k)))
                r={1+p.v,k+p.k};
        }
    }
    return tabla;
}

struct Arbol {
    int d, modulo, w;
    const vector<Precio> &precio;
    vector<vector<unsigned>> datos;
    map<pair<unsigned,unsigned>,unsigned> ids;
    vector<pair<unsigned,unsigned>> hijos={{0,0},{1,1},{2,2}};

    Arbol(int prof, int w_, const vector<Precio> &p):
        d(prof),modulo(int(tres[d])),w(w_),precio(p),datos(fechas*d) {}

    unsigned firma(int j,int r,int c) {
        if (r==d) return 2;  // desde aquí el estado es común a todos los del peso w
        if (w+r<minimo[j]) return 1;
        auto &fila=datos[j*d+r];
        if (fila.empty()) fila.resize(modulo);
        unsigned &v=fila[c];
        if (v!=0) return v;
        auto e=precio[c];
        assert(e.v<=d && j<fechas && w+r<pesos);
        if ((__uint128_t(tres[w+r])<<e.k)<(__uint128_t(tres[e.v])<<j)) return v=1;
        int par=(c+(c%2)*modulo)/2;
        int b=3*c+1, impar=((b+(b%2)*modulo)/2)%modulo;
        unsigned x=firma(j+1,r,par);
        unsigned y=firma(j+1,r+1,impar);
        auto [it,nuevo]=ids.emplace(make_pair(x,y),unsigned(hijos.size()));
        if (nuevo) hijos.push_back({x,y});
        return v=it->second;
    }

    string separar(unsigned x,unsigned y) const {
        string camino;
        while (x>2 && y>2 && x!=y) {
            auto [px,ix]=hijos[x];
            auto [py,iy]=hijos[y];
            if (px!=py) { camino+="P"; x=px; y=py; }
            else { camino+="I"; x=ix; y=iy; }
        }
        assert(x!=y && x!=2 && y!=2 && min(x,y)==1);
        return camino.empty() ? "-" : camino;
    }
};

void clasificar(int d,const vector<Precio> &p,const vector<Padre> &padres,
                ofstream &detalle,ofstream &testigos) {
    int total=0,diversos=0,coinciden=0;
    cout << d;
    for (int w=11;w<=16;++w) {
        Arbol arbol(d,w,p);
        map<unsigned,vector<int>> grupos;
        map<int,unsigned> datos;
        unsigned piloto=0;
        for (const auto &r:padres) if (r.w==w) {
            int c=r.y%arbol.modulo;
            unsigned firma=arbol.firma(16,0,c);
            grupos[firma].push_back(r.a);
            datos[c]=firma;
            if (r.a==212383) piloto=firma;
        }
        for (const auto &[c,f]:datos)
            detalle << d << ',' << w << ',' << c << ',' << grupos.at(f).front()
                    << ',' << grupos.at(f).size() << '\n';
        for (auto i=grupos.begin();i!=grupos.end();++i) {
            for (auto j=next(i);j!=grupos.end();++j) {
                testigos << d << ',' << w << ',' << i->second[0] << ',' << j->second[0]
                         << ',' << arbol.separar(i->first,j->first) << '\n';
            }
        }
        if (piloto) coinciden=int(grupos.at(piloto).size());
        diversos+=int(datos.size());
        total+=int(grupos.size());
        cout << ',' << grupos.size();
    }
    cout << ',' << diversos << ',' << total << ',' << coinciden << endl;
}

int main(int argc,char **argv) {
    if (argc!=5) {
        cerr << "Uso igualdades PADRES D_MAX DETALLE TESTIGOS\n";
        return 2;
    }
    int dmax=stoi(argv[2]);
    if (dmax<1 || dmax>tope) return 2;
    tres[0]=1;
    for (int k=1;k<pesos;++k) tres[k]=3*tres[k-1];
    for (int j=1;j<fechas;++j) {
        int w=minimo[j-1];
        minimo[j]=w+(tres[w]<(Largo(1)<<j));
    }
    auto padres=leer(argv[1]);
    ofstream detalle(argv[3]),testigos(argv[4]);
    detalle << "d,w,c,base,cantidad\n";
    testigos << "d,w,a,b,palabra\n";
    vector<Precio> p(1);
    cout << "d,w11,w12,w13,w14,w15,w16,estados,grupos,como212383\n";
    for (int d=1;d<=dmax;++d) {
        p=ampliar(p,d);
        clasificar(d,p,padres,detalle,testigos);
    }
}
