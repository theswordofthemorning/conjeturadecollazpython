// Ratón y Leonas. Búsqueda de certificados para CosteFlexible.lean.
// La elección de rutas es heurística. Lean comprueba el grafo resultante
// sin necesitar la optimización, las puntuaciones ni el programa de búsqueda.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using namespace std;
using Entero = int64_t;
using Grande = __int128;
constexpr int base = 313028;
constexpr int inicial = 26083328;
constexpr int limite = 500;

struct Tasa {
    Entero a, u;
};

struct Nodo {
    int c = 0, x = 0, b = 0, previo = 0, largo = 0, d = 0;
    Entero peso = 0;
};

Tasa tasas[limite + 1];
vector<Nodo> tabla[502];
map<pair<int,int>,int> id;
vector<pair<int,Nodo>> usados;

int ancho(int n, int b) {
    int m = b-1;
    return max(183, (317*(n-1)-200*238 + 200*m-1)/(200*m));
}

int cambio(int d, int x, int z) {
    auto [a,u] = tasas[d];
    if (z < 0) return (50*u*x - 50*a*(155*65536) - 65536*u)/(50*(u-a));
    return (143*50*u*x + 50*1790*a*z - 143*u*65536)/(50*(143*u+1647*a));
}

void colocar(Nodo &p, Nodo h) {
    if (p.x < h.x || (p.x == h.x && h.c < p.c)) p = h;
}

// La frontera de cada nivel se redondea por coste para buscar, conservando
// en cada nodo el coste exacto. Dos listas crecientes se recorren por fusión.
void ampliar(vector<Nodo> &capa, int k, int b, int paso, int maximo) {
    int n = 4802+13*k;
    int d = ancho(n,b);
    if (d <= limite) {
        auto &v = tabla[k-b];
        int duracion = 63+d*b;
        for (int j=0; j<int(v.size()); ++j) {
            int c = v[j].c+duracion;
            if (c > maximo) break;
            int x = cambio(d,v[j].x,-1);
            colocar(capa[(c-base+paso-1)/paso],{c,x,b,j,-1,d});
        }
    }
    d = ancho(n-13,b);
    if (d > limite || k <= b) return;
    auto &u = tabla[k-b-1];
    auto &z = tabla[k-1];
    if (u.empty() || z.empty()) return;
    int t = 123+63+d*b;
    int j = 0, l = 0;
    for (;;) {
        int c = max(u[j].c+t,z[l].c+278);
        if (c > maximo) break;
        while (j+1 < int(u.size()) && u[j+1].c+t <= c) ++j;
        while (l+1 < int(z.size()) && z[l+1].c+278 <= c) ++l;
        int x = cambio(d,u[j].x,z[l].x);
        colocar(capa[(c-base+paso-1)/paso],{c,x,b,j,l,d});
        if (j+1 == int(u.size()) && l+1 == int(z.size())) break;
        if (l+1 == int(z.size()) || (j+1 < int(u.size()) && u[j+1].c+t < z[l+1].c+278)) ++j;
        else ++l;
    }
}

int extraer(int k, int j) {
    auto it = id.find({k,j});
    if (it != id.end()) return it->second;
    Nodo p = tabla[k][j];
    if (k > 0) {
        if (p.largo >= 0) p.largo = extraer(k-1,p.largo);
        p.previo = extraer(k-p.b-(p.largo>=0),p.previo);
    }
    int i = usados.size();
    id[{k,j}] = i;
    usados.push_back({k,p});
    return i;
}

int indice(int k, int c) {
    const auto &v = tabla[k];
    auto h = upper_bound(v.begin(),v.end(),c,[](int t, const Nodo &n) { return t < n.c; });
    return int(h-v.begin())-1;
}

Nodo reponer(int k, int c, int dmax) {
    int n = 4802+13*k;
    Nodo r;
    for (int j=0; j<=1; ++j) {
        int l = j ? indice(k-1,c-278) : -1;
        if (j && l < 0) continue;
        for (int b=2; b<=100 && b+j<=k; ++b) {
            int d = ancho(n-13*j,b);
            if (d > dmax) continue;
            int t = 63+123*j+d*b;
            int i = indice(k-b-j,c-t);
            if (i < 0) continue;
            const auto &h = tabla[k-b-j][i];
            int x = cambio(d,h.x,j ? tabla[k-1][l].x : -1);
            int nuevo = h.c+t;
            if (j) nuevo = max(nuevo,tabla[k-1][l].c+278);
            colocar(r,{nuevo,x,b,i,l,d});
        }
    }
    return r;
}

// Reducir el tamaño del certificado. El peso solo guía la selección de
// presupuestos a reconsiderar, por eso se puede redondear hacia abajo.
void reducir(Entero corte, int margen, int dmax) {
    map<int,vector<int>> lista;
    usados.back().second.peso = 100000000000000000LL;
    for (int i=int(usados.size())-1; i>0; --i) {
        auto [k,p] = usados[i];
        auto [a,u] = tasas[p.d];
        auto &h = usados[p.previo].second;
        Grande w = p.peso;
        if (p.largo < 0) h.peso += u*w/(u-a);
        else {
            Entero divisor = 143*u+1647*a;
            usados[p.largo].second.peso += 1790*a*w/divisor;
            h.peso += 143*u*w/divisor;
        }
        if (w >= corte || i+1 == int(usados.size())) lista[k].push_back(p.c);
    }
    usados.clear();
    id.clear();
    for (int k=1; k<=501; ++k) tabla[k].clear();
    for (auto &[k,costes] : lista) {
        sort(costes.begin(),costes.end());
        auto &v = tabla[k];
        for (int c : costes) {
            auto h = reponer(k,c+margen,dmax);
            if (h.c && (v.empty() || v.back().x < h.x)) v.push_back(h);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 8) {
        cerr << "Uso: reloj_inverso poligonos.csv bloques paso coste corte margen dmax\n";
        return 1;
    }
    ifstream f(argv[1]);
    string cabecera;
    getline(f,cabecera);
    assert(cabecera == "D,s,t");
    for (int i=183; i<=limite; ++i) {
        int d,s,t;
        char a,b;
        f >> d >> a >> s >> b >> t;
        assert(f && i == d && a == ',' && b == ',' && s > 0 && t > 0 && s+t <= 550);
        tasas[d] = {(d-91)*t,d*(s+t)};
    }
    int n = stoi(argv[2]), paso = stoi(argv[3]), coste = stoi(argv[4]);
    Entero corte = stoll(argv[5]);
    int margen = stoi(argv[6]), dmax = stoi(argv[7]);
    assert(1 <= n && n <= 501 && 1 <= paso && paso <= 1000);
    assert(base < coste && coste < 500000 && 0 <= margen && margen <= 5000);
    assert(183 <= dmax && dmax <= limite && 0 <= corte);
    int techo = coste+paso;
    tabla[0].push_back({base,inicial,0,-1,-1,0});
    vector<Nodo> capa(3+(techo-base)/paso);
    for (int k=1; k<=n; ++k) {
        fill(capa.begin(),capa.end(),Nodo{});
        for (int b=2; b<=min(100,k); ++b) ampliar(capa,k,b,paso,techo);
        auto &v = tabla[k];
        for (auto &p : capa) {
            if (p.x > 0 && (v.empty() || p.x > v.back().x)) v.push_back(p);
        }
    }
    int j = indice(n,coste);
    if (j < 0) return 2;
    extraer(n,j);
    reducir(corte,margen,dmax);
    if (tabla[n].empty()) return 3;
    extraer(n,int(tabla[n].size())-1);
    for (int i=0; i<int(usados.size()); ++i) {
        const auto &[k,p] = usados[i];
        cout << i << ' ' << k << ' ' << p.c << ' ' << p.x << ' ' << p.b << ' '
             << p.previo << ' ' << p.largo << ' ' << p.d << '\n';
    }
}
