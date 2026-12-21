// Cota de la suma de recíprocos en entradas impares menores que 2^p.
// Para un vértice x, s[x] excluye x. Las excursiones altas no cobran,
// pero sus sitios intermedios siguen siendo posibles destinos.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using N = std::uint64_t;
using U = std::uint32_t;
constexpr N unidad = N(1) << 47;
constexpr N seguro = N(1) << 62;

N paso(N y) {
    assert(0 < y && y < seguro);
    return y/2 + (y&1)*(y+1);
}

N cobra(N y) {
    return y%2 ? (unidad+y-1)/y : 0;
}

struct Padre {
    N a, Y, coste = 0;
};

struct Segmento {
    N l, r;
    U id;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    U bits=std::stoul(argv[1]);
    assert(8<=bits && bits<=29);
    const N techo=N(1)<<bits;
    std::vector<N> s(techo);
    std::vector<Padre> padres;
    std::vector<Segmento> tramos;
    std::vector<N> cortes={techo,seguro};
    N a,Y;
    while (std::cin>>a>>Y) {
        assert(2<a && a<Y && Y<seguro);
        U id=padres.size();
        padres.push_back({a,Y});
        for (N c=Y+1,k=1; c-k<seguro; c*=3,k*=2) {
            assert(c < UINT64_MAX/3);
            if (c<=techo) continue;
            N l=std::max(c-k,techo), r=std::min(c,seguro);
            tramos.push_back({l,r,id});
            cortes.push_back(l);
            cortes.push_back(r);
        }
    }
    assert(std::cin.eof() && padres.size()==6800);
    std::sort(cortes.begin(),cortes.end());
    cortes.erase(std::unique(cortes.begin(),cortes.end()),cortes.end());
    std::vector<N> altos(cortes.size());
    // Relajar a lo largo de cada órbita hasta una etiqueta ya suficiente.
    for (U x=3; x<techo; ++x) {
        N y=x,q=s[x];
        while (y>2) {
            if (y<techo) {
                assert(q < (N(1)<<62));
                q+=cobra(y);
            }
            y=paso(y);
            if (y<techo) {
                if (q<=s[y]) break;
                s[y]=q;
            }
        }
    }
    // Comprobar la desigualdad de cada arco entre vértices pequeños.
    // Guardar al pasar los máximos sobre los destinos altos.
    for (U x=3; x<techo; ++x) {
        assert(s[x] < (N(1)<<62));
        N y=paso(x), q=s[x]+cobra(x);
        while (y>=techo) {
            assert(y<seguro);
            U idx=std::upper_bound(cortes.begin(),cortes.end(),y)-cortes.begin()-1;
            altos[idx]=std::max(altos[idx],q);
            y=paso(y);
        }
        if (y>2) assert(s[y]>=q);
    }
    for (auto e : tramos) {
        auto k=std::lower_bound(cortes.begin(),cortes.end(),e.l)-cortes.begin();
        while (cortes[k]<e.r) {
            padres[e.id].coste=std::max(padres[e.id].coste,altos[k]);
            ++k;
        }
    }
    std::cout<<"representante,destino16,techo,unidad,coste\n";
    for (auto f : padres) {
        for (N c=f.Y+1,k=1; c-k<techo; c*=3,k*=2) {
            for (N j=c-k; j<std::min(c,techo); ++j)
                f.coste=std::max(f.coste,s[j]);
        }
        std::cout<<f.a<<','<<f.Y<<','<<techo<<','<<unidad<<','<<f.coste<<'\n';
    }
}
