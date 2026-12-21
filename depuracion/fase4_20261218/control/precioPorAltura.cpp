// Segundo recorrido por orden de tiempo restante hasta 1. Se indexan
// los intervalos mediante los 15 bits principales del valor consultado.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using N=std::uint64_t;
constexpr N unidad=N(1)<<47;

N T(N x) {
    assert(x>0 && x < (N(1)<<62));
    return (x&1) ? (3*x+1)>>1 : x>>1;
}

unsigned clave(N x) {
    assert(x >= (N(1)<<14));
    unsigned d = 63-__builtin_clzll(x);
    return (d-14)*16384 + (x>>(d-14))-16384;
}

struct Padre {
    N origen, objetivo, mayor=0;
};
struct Banda {
    N bajo,alto;
    unsigned id;
};

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    unsigned bits=std::stoul(argv[1]);
    assert(16<=bits && bits<=29);
    unsigned R=1U<<bits;
    std::vector<Padre> filas;
    std::vector<std::vector<Banda>> indices(50*16384);
    N a;
    while (std::cin>>a) {
        N y=a;
        for (unsigned i=0; i<16; ++i) y=T(y);
        assert(y>a && a>2);
        unsigned id=filas.size();
        filas.push_back({a,y});
        N v=y+1,w=1;
        while (v-w < (N(1)<<62)) {
            if (v>R) {
                N lo=std::max<N>(R,v-w);
                N hi=std::min<N>(v-1,(N(1)<<62)-1);
                for (unsigned k=clave(lo); k<=clave(hi); ++k)
                    indices.at(k).push_back({lo,hi,id});
            }
            assert(v<std::numeric_limits<N>::max()/3);
            v*=3;
            w*=2;
        }
    }
    assert(filas.size()==6800 && std::cin.eof());
    std::vector<unsigned> orden(R-3),cuenta(2048);
    {
        std::vector<unsigned short> tiempo(R);
        for (unsigned x=2; x<R; ++x) {
            N u=T(x);
            unsigned k=1;
            while (u>=x) {
                u=T(u);
                ++k;
            }
            k+=tiempo[u];
            assert(k<cuenta.size());
            tiempo[x]=k;
            if (x>2) ++cuenta[k];
        }
        for (unsigned k=1; k<cuenta.size(); ++k) cuenta[k]+=cuenta[k-1];
        for (unsigned x=3; x<R; ++x) orden[--cuenta[tiempo[x]]]=x;
    }
    std::vector<N> s(R);
    for (auto it=orden.rbegin(); it!=orden.rend(); ++it) {
        N x=*it;
        assert(x>2 && x<R && s[x]<(N(1)<<62));
        N precio=s[x]+((x&1) ? (unidad-1)/x+1 : 0);
        N y=T(x);
        while (y>=R) {
            assert(y<(N(1)<<62));
            for (const auto& b : indices[clave(y)]) {
                if (b.bajo<=y && y<=b.alto)
                    filas[b.id].mayor=std::max(filas[b.id].mayor,precio);
            }
            y=T(y);
        }
        if (y>2) s[y]=std::max(s[y],precio);
    }
    std::cout<<"representante,destino16,techo,unidad,coste\n";
    for (auto f : filas) {
        N bajo=f.objetivo;
        for (N ancho=1; bajo<R; ancho*=2) {
            auto fin=s.begin()+std::min<N>(R,bajo+ancho);
            f.mayor=std::max(f.mayor,*std::max_element(s.begin()+bajo,fin));
            bajo=3*bajo+ancho;
        }
        std::cout<<f.origen<<','<<f.objetivo<<','<<R<<','<<unidad<<','<<f.mayor<<'\n';
    }
}
