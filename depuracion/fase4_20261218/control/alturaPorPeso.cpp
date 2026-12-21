// Primeros dieciocho bits por pesos exactos. Doce bits siguientes
// con lista de márgenes de altura según la fecha del salto.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

using N=std::uint64_t;
using Ancho=__uint128_t;
constexpr unsigned D=18, M=1u<<D, L=12, B=1u<<L, J=378, R=(J-D)/L;
static_assert(D+R*L==J);
struct Salto {
    unsigned z,w;
    std::array<unsigned char,R> minimo;
};
std::array<Salto,B> saltos{};
unsigned piso[J+1], escala[D+1];

void preparar(){
    escala[0]=1;
    for(unsigned i=1;i<=D;i++)escala[i]=3*escala[i-1];
    for(unsigned i=1;i<=J;i++){
        std::cin>>piso[i];
        assert(std::cin&&piso[i]>0&&piso[i]<256);
    }
    for(unsigned a=0;a<B;a++){
        Salto& s=saltos[a];
        s.z=a;
        for(unsigned k=1;k<=L;k++){
            s.w+=s.z&1;
            s.z=s.z%2?(3*s.z+1)/2:s.z/2;
            for(unsigned h=0;h<R;h++){
                unsigned p=piso[D+h*L+k];
                if(p>s.w+s.minimo[h])s.minimo[h]=p-s.w;
            }
        }
    }
}

int main(int argc,char**argv){
    assert(argc==2);
    N tope=std::stoull(argv[1]);
    assert(tope>0&&tope<N(1)<<40);
    preparar();
    N clases=0,entradas=0,altas=0;
    for(unsigned a=1;a<M;a+=2){
        N z=a;
        unsigned w=0,k;
        for(k=1;k<=D;k++){
            w+=z&1;
            if(w<piso[k])break;
            z=z%2?(3*z+1)/2:z/2;
        }
        if(k<=D)continue;
        ++clases;
        for(N x=a,q=0;x<=tope;x+=M,++q){
            ++entradas;
            Ancho v=z+q*escala[w];
            unsigned p=w,h;
            for(h=0;h<R;h++){
                const Salto& s=saltos[unsigned(v)&(B-1)];
                if(p<s.minimo[h])break;
                p+=s.w;
                assert((v>>L)<(Ancho(1)<<106));
                v=s.z+(v>>L)*escala[s.w];
            }
            if(h!=R)continue;
            assert((v>>64)==0);
            std::cout<<x<<' '<<N(v)<<' '<<p<<'\n';
            ++altas;
        }
    }
    std::cerr<<"Pesos "<<clases<<' '<<entradas<<' '<<altas<<'\n';
}
