// Cotas normalizadas por el cuadrado de la ganancia.
// p=-1 permite un destino con pendiente inicial triple.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using N=std::uint64_t;
struct Par { N inf, sup; };

int main(int argc, char** argv) {
    assert(argc==2);
    int hilos=std::stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    int tritos,corte,pares;
    N unidad;
    std::cin>>tritos>>corte>>unidad>>pares;
    assert(std::cin && 3<=tritos && tritos<=10 && 1<pares && pares<=corte && corte<=1024);
    assert(1<=unidad && unidad<=10000000000000ULL);
    int M=1;
    for (int i=0;i<tritos;++i) M*=3;
    int C=M/3;
    std::vector<Par> actual,sig;
    int antes=0;
    for (int d=corte;d>=0;--d) {
        int l,t;
        std::cin>>l>>t;
        assert(std::cin && l==d && 1<=t && t<=d+1 && (d==corte || (t<=antes && antes<=t+1)));
        std::vector<Par> techos(t+2);
        for (auto& u:techos) {
            std::cin>>u.inf>>u.sup;
            assert(std::cin && u.inf<=u.sup && u.sup-u.inf<=1 && u.sup<=M*unidad);
        }
        actual.resize((t+2)*M);
        assert(techos[t+1].sup<=unidad && techos[t].inf>=unidad);
        std::fill(actual.begin()+(t+1)*M,actual.end(),techos.back());
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for (int a=0;a<=t;++a) {
            Par* salida=actual.data()+a*M;
            N cap=techos[a].sup;
            if (d==corte) {
                for (int z=0;z<M;++z) salida[z]={0,z%3 ? cap : 0};
                continue;
            }
            const Par* par=sig.data()+a*M;
            const Par* impar=par+M;
            for (int i=0;i<C;++i) {
                int z=3*i;
                salida[z]={0,0};
                int r=2*z+2;
                if (r>=M) r-=M;
                salida[z+1]={par[r].inf/4,std::min(cap,(par[r].sup+3)/4)};
                r+=2;
                if (r>=M) r-=M;
                int b=2*i+1;
                if (b>=C) b-=C;
                N li=3*(impar[b].inf+impar[b+C].inf+impar[b+2*C].inf);
                N ls=3*(impar[b].sup+impar[b+C].sup+impar[b+2*C].sup);
                salida[z+2]={std::max(par[r].inf,li)/4,std::min(cap,(par[r].sup+ls+3)/4)};
            }
        }
        sig.swap(actual);
        antes=t;
        if (d<pares) {
            for (int p=-1;p<=0;++p) {
                for (int z=0;z<M;++z) {
                    auto u=sig[(p+1)*M+z];
                    assert(u.inf<=u.sup && u.sup<=M*unidad);
                    std::cout<<d<<' '<<p<<' '<<z<<' '<<u.inf<<' '<<u.sup<<'\n';
                }
            }
        }
    }
    N extra;
    assert(!(std::cin>>extra) && std::cin.eof() && std::cout);
}
