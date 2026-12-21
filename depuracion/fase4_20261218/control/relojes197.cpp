// Prefijos directos, agrupados por el resto ternario del destino.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>

using Tipo = std::uint64_t;
using Ancho = __uint128_t;
using namespace std;

struct Hash {
    size_t operator()(Ancho n) const {
        return hash<Tipo>{}(Tipo(n)^(Tipo(n>>64)*0x9e3779b97f4a7c15ULL));
    }
};

struct Entrada {
    Ancho clave, precio;
    Tipo bits;
    int m;
};

struct Grupo {
    vector<int> padres;
    array<Tipo,7> cuenta{};
    Tipo uno=0;
    int m=0;
};

array<Grupo,65536> grupos;
vector<int> marcas[6];
array<unordered_set<Ancho, Hash>,5> menores;
vector<Entrada> mismo;
Ancho potencias[50];
int peso[6];

void prefijos(int r, int q, int a, int b, int l, Ancho B, Tipo palabra) {
    if (a) prefijos(r,q,a-1,b,l+1,3*B+(Tipo(1)<<l),palabra+(Tipo(1)<<l));
    if (b && (l || r==5)) prefijos(r,q,a,b-1,l+1,B,palabra);
    if (a || b) return;
    int espacio=388-(334+q+l);
    assert(espacio>=0);
    for (int m:marcas[q]) {
        Ancho C=(B+(Ancho(m)<<l))<<espacio;
        Ancho z=C%potencias[peso[r]];
        if (r==5) mismo.push_back({z,C,palabra,m});
        else menores[r].insert(z);
    }
}

int main(int argc, char** argv) {
    if (argc!=3) return 2;
    ifstream rutas(argv[1]), padres(argv[2]);
    string fila;
    getline(rutas,fila);
    int e,x;
    char coma;
    while (rutas>>e>>coma>>x) {
        assert(coma==',' && 137<=e && e<=142);
        marcas[e-137].push_back(x);
    }
    int n=0;
    while (padres>>x) {
        getline(padres,fila);
        int v=x, codigo=0;
        for (int i=0; i<16; ++i) {
            if (v%2) codigo+=1<<i;
            v=v%2 ? (3*v+1)/2 : v/2;
        }
        grupos[codigo].padres.push_back(x);
        n++;
    }
    assert(n==6800);
    potencias[0]=1;
    for (int i=1; i<=49; ++i) potencias[i]=3*potencias[i-1];
    for (int r=0; r<=5; ++r) {
        int a=0;
        while ((potencias[a]<<(54-r-a))<potencias[49]) ++a;
        assert(a<=49 && (a==49)==(r==5));
        peso[r]=a;
        for (int q=0; q<=r; ++q) prefijos(r,q,a,r-q,0,0,0);
    }
    sort(mismo.begin(),mismo.end(),[](const Entrada& a,const Entrada& b) {
        if (a.clave!=b.clave) return a.clave<b.clave;
        return a.precio>b.precio;
    });
    assert(mismo.size()==7342256);
    Ancho anterior=potencias[49];
    bool primero=false;
    int fecha=-1;
    for (const Entrada& i:mismo) {
        primero=(i.clave!=anterior);
        if (primero) {
            anterior=i.clave;
            for (fecha=0; fecha<5; ++fecha) {
                if (menores[fecha].count(i.clave%potencias[peso[fecha]])) break;
            }
        }
        int f=(fecha==5 && primero) ? 6 : fecha;
        Grupo& g=grupos[i.bits&65535];
        if (f==6 && g.uno==0) {
            g.uno=i.bits;
            g.m=i.m;
        }
        g.cuenta[f]++;
    }
    cout<<"r,375,378,380,383,386,388,lento,bits,m\n";
    for (auto& g:grupos) {
        for (int r:g.padres) {
            cout<<r;
            for (auto c:g.cuenta) cout<<','<<c;
            cout<<','<<g.uno<<','<<g.m<<'\n';
        }
    }
}
