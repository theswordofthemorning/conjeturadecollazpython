// Para cada candidato se busca el primer z menor que el representante
// que toca la banda o el vecino. El recorrido se corta en la primera caída.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

using N=std::uint64_t;
using U=std::uint32_t;
using V=__uint128_t;
constexpr N salto=N(1)<<62;
constexpr V cota=V(1)<<110;
constexpr unsigned bits=18;
constexpr U base=1u<<bits;
struct Candidato {
    N r,t,a,d,w,Y;
};
struct Franja {
    V bajo,alto;
    N a;
    U id;
    int otra;
    bool derecha;
};
struct Hallado {
    N excluye=0, socio=0;
    U fecha=0,peso=0;
    void guardar(N z, U j, U w, bool derecha) {
        if (derecha) {
            if (!socio || z<socio) {
                socio=z;
                fecha=j;
                peso=w;
            }
        } else if (!excluye || z<excluye) excluye=z;
    }
};

U clave(N x) {
    if (x<base*2) return x;
    U k=63-__builtin_clzll(x)-bits;
    return base*k+(x>>k);
}

U nivel(V x) {
    if(x<(V(1)<<64))return clave(N(x));
    U k=127-__builtin_clzll(N(x>>64))-bits;
    return base*k+U(x>>k);
}

void recorrer(V& alto,U& i,U& w,N z,V& maximo,
              const std::vector<int>& p,const std::vector<Franja>& franjas,
              std::vector<Hallado>& registro) {
    while(alto>=salto){
        assert(alto<cota && i<100000);
        if(alto>maximo)maximo=alto;
        for(int j=p[nivel(alto)];j>=0;j=franjas[j].otra) {
            const auto& f=franjas[j];
            if (z<f.a && f.bajo<=alto && alto<=f.alto)
                registro[f.id].guardar(z,i,w,f.derecha);
        }
        ++i;
        w+=alto%2;
        alto=alto%2 ? (3*alto+1)/2 : alto/2;
    }
}

int main(int argc,char** argv){
    assert(argc==2);
    int hilos=std::stoi(argv[1]);
    assert(hilos>0 && hilos<=12);
    std::vector<Candidato> lista;
    std::vector<int> p(94*base,-1);
    std::vector<Franja> franjas;
    N limite=0;
    Candidato e;
    while(std::cin>>e.r>>e.t>>e.a>>e.d>>e.w>>e.Y){
        assert(2<e.a && e.a<e.Y && e.Y<salto/4);
        U id=lista.size();
        lista.push_back(e);
        limite=std::max(limite,e.a);
        auto poner=[&](V lo,V hi,bool derecha){
            for(U i=nivel(lo);i<=nivel(hi);++i){
                assert(i<p.size() && franjas.size()<INT32_MAX);
                franjas.push_back({lo,hi,e.a,id,p[i],derecha});
                p[i]=int(franjas.size())-1;
            }
        };
        poner(3*e.Y+2,3*e.Y+2,true);
        for(V y=e.Y+1,k=1;y-k<cota;y*=3,k*=2){
            poner(y-k,std::min(cota-1,y-1-(k==2)),false);
        }
    }
    assert(std::cin.eof() && limite>0);
    std::vector<std::vector<Hallado>> estados(hilos,std::vector<Hallado>(lista.size()));
    V maximo=0;
    N n=0;
    #pragma omp parallel for num_threads(hilos) schedule(static) reduction(max:maximo) reduction(+:n)
    for(N z=3;z<limite;z+=2){
        auto& registro=estados[omp_get_thread_num()];
        N x=z;
        U i=0,w=0;
        while(x>=z){
            assert(x<salto && i<100000);
            w+=x%2;
            x=(x&1) ? (3*x+1)/2 : x/2;
            ++i;
            if (x<=z) {
                assert(x<z);
                break;
            }
            if (x>=salto) {
                V alto=x;
                recorrer(alto,i,w,z,maximo,p,franjas,registro);
                x=N(alto);
            }
            if (x>maximo) maximo=x;
            for(int j=p[clave(x)];j>=0;j=franjas[j].otra) {
                const auto& f=franjas[j];
                if (z<f.a && f.bajo<=x && x<=f.alto)
                    registro[f.id].guardar(z,i,w,f.derecha);
            }
        }
        n+=i;
    }
    for(U i=0;i<lista.size();++i) {
        auto c=lista[i];
        Hallado h;
        for(const auto& datos:estados){
            auto s=datos[i];
            if(s.excluye)h.guardar(s.excluye,0,0,false);
            if(s.socio)h.guardar(s.socio,s.fecha,s.peso,true);
        }
        std::cout<<c.r<<','<<c.t<<','<<c.a<<','<<c.d<<','<<c.w<<','<<c.Y<<','
                 <<h.excluye<<','<<h.socio<<','<<h.fecha<<','<<h.peso<<'\n';
    }
    std::cerr<<limite<<' '<<N(maximo>>64)<<'*'<<N(maximo)<<' '<<n<<'\n';
}
