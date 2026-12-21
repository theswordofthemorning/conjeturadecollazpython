// Descartar al ver un sitio menor, sin consultar el peso en el descarte.
// Si los extremos sobreviven, se contrastan todos los pasos intermedios.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using N=std::uint64_t;
using Grande=__uint128_t;
constexpr int K=14,M=1<<K,J=378;
static_assert(J%K==0);
struct Formula { unsigned fijo,factor; };
Formula bloque[M];

template<typename T>
T avanzar(T v){
    return (v>>1)+(v&1)*(v+1);
}

void verificar(N y){
    unsigned w=0;
    Grande z=y;
    for(int i=1;i<=J;i++){
        w+=z%2;
        if(w*7863<=4961u*i)return;
        assert(z<(Grande(1)<<125));
        z=avanzar(z);
    }
    assert(z==N(z));
    std::cout<<y<<' '<<N(z)<<' '<<w<<'\n';
}

int main(int argc,char**argv){
    assert(argc==2);
    N tope=std::stoull(argv[1]);
    assert(0<tope&&tope<(N(1)<<40));
    std::vector<unsigned> clases;
    for(unsigned r=0;r<M;r++){
        N a=r,b=r+M;
        bool cae=false;
        for(int k=1;k<=K;k++){
            a=avanzar(a);
            b=avanzar(b);
            if(a<r&&b-a<M)cae=true;
        }
        bloque[r]={unsigned(a),unsigned(b-a)};
        if(!cae&&r!=0)clases.push_back(r);
    }
    // El resto 0 empieza en un par. Se visita por cocientes ascendentes.
    N entradas=0,dudosos=0;
    for(N t=0;t<=tope/M;t++){
        for(unsigned r:clases){
            N x=(t<<K)+r;
            if(x>tope)break;
            ++entradas;
            Grande v=x;
            int k=0;
            while(k<J){
                auto s=bloque[unsigned(v)%M];
                assert((v>>K)<(Grande(1)<<104));
                v=(v>>K)*s.factor+s.fijo;
                if(v<x)break;
                k+=K;
            }
            if(k==J){
                ++dudosos;
                verificar(x);
            }
        }
    }
    std::cerr<<"Sitios "<<clases.size()<<' '<<entradas<<' '<<dudosos<<'\n';
}
