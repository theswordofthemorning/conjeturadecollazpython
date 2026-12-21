// Auditoría independiente. Agrupa residuos que coinciden tras 16 pasos
// y calcula el destino final de cada grupo. Se conservan, uno a uno,
// los orígenes z con destino mayor que 2, sin deduplicar entre longitudes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

using N=std::uint64_t;
using D=__uint128_t;
constexpr unsigned M=1u<<16;
constexpr unsigned h=12;
constexpr unsigned base=1u<<h;
constexpr unsigned pequeno=1u<<21;

struct Formula {
    unsigned a;
    unsigned b;
};
struct Grupo {
    unsigned a, b, desde, hasta;
};
std::vector<unsigned> residuos;
std::vector<Grupo> grupos;
std::array<Formula,base> tabla;
std::vector<unsigned short> minutos(pequeno);
std::vector<N> lista;

N T(N y) {
    assert(0<y && y < (N(1)<<62));
    return y/2+(y%2)*(y+1);
}

void preparar() {
    std::map<std::pair<unsigned,unsigned>,std::vector<unsigned>> cubos;
    for (unsigned r=1;r<M;r+=2) {
        N y=r, z=M+r;
        for (unsigned i=0;i<16;++i) {
            y=T(y);
            z=T(z);
        }
        assert(y<z && z<(N(1)<<32));
        cubos[{z-y,y}].push_back(r);
    }
    for (auto& fila:cubos) {
        unsigned inicio=residuos.size();
        residuos.insert(residuos.end(),fila.second.begin(),fila.second.end());
        grupos.push_back({fila.first.first,fila.first.second,inicio,unsigned(residuos.size())});
    }
    assert(residuos.size()==M/2);
    for (N r=0;r<base;++r) {
        N a=1, b=0;
        for (unsigned i=0;i<h;++i) {
            if (((a*r+b)>>i)&1) {
                a*=3;
                b=3*b+(N(1)<<i);
            }
        }
        assert(a<=(N(1)<<20) && b<(N(1)<<32));
        tabla[r]={unsigned(a),unsigned(b)};
    }
    for (unsigned r=2;r<pequeno;++r) {
        N u=r;
        unsigned n=0;
        while (u>=pequeno || (u!=1 && !minutos[u])) {
            u=T(u);
            ++n;
        }
        n+=minutos[u];
        assert(n<400);
        minutos[r]=n;
    }
    assert(*std::max_element(minutos.begin(),minutos.end())==349);
}

// Evaluación lenta independiente para la frontera de las palabras grandes.
bool amplia(D y, unsigned resto) {
    while (resto-->0 && y>2) {
        assert(y<(D(1)<<125));
        y = y&1 ? (3*y+1)/2 : y/2;
    }
    return y>2;
}

bool elevado(N y, unsigned resto) {
    while (y>=pequeno && resto>=h) {
        const auto c=tabla[y&(base-1)];
        D v=(D(y)*c.a+c.b)>>h;
        resto-=h;
        if (v>>64) return amplia(v,resto);
        y=N(v);
    }
    if (y<pequeno && resto>=minutos[y]) return false;
    return amplia(y,resto);
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    preparar();
    unsigned L=0, anterior=0;
    N u,v,cuantos=0,cuenta=0,fin=0;
    while (std::cin>>L>>u>>v) {
        assert(L>=16 && L>=anterior && 0<u && u<v && v<(N(1)<<50));
        if (L!=anterior) {
            if (anterior)
                std::cerr<<anterior<<','<<cuantos<<','<<cuenta<<'\n';
            cuantos=cuenta=fin=0;
        }
        assert(fin<u);
        anterior=L; fin=v;
        cuantos+=v/2-u/2;
        for (N q=u/M;q<=(v-1)/M;++q) {
            lista.clear();
            for (const auto& g:grupos) {
                N sitio=q*g.a+g.b;
                if (!elevado(sitio,L-16)) continue;
                for (unsigned k=g.desde;k<g.hasta;++k) {
                    N x=q*M+residuos[k];
                    if (u<=x && x<v) lista.push_back(x);
                }
            }
            std::sort(lista.begin(),lista.end());
            cuenta+=lista.size();
            for (auto x:lista) std::cout<<L<<' '<<x<<'\n';
        }
    }
    assert(std::cin.eof() && anterior);
    std::cerr<<anterior<<','<<cuantos<<','<<cuenta<<'\n';
}
