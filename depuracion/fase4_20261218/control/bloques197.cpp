// Segundo recorrido. Composición de B pasos por el resto módulo 2^B.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Grande = __uint128_t;
using Tipo = std::uint64_t;

struct Bloque {
    Tipo salida, pendiente;
    int peso;
};

int main(int argc, char** argv) {
    if (argc!=5) return 2;
    int k=std::stoi(argv[1]), e=std::stoi(argv[2]), b=std::stoi(argv[4]);
    Tipo n=std::stoull(argv[3]);
    assert(1<=k && k<=300 && 0<=e && e<=200 && n<(1ULL<<40) && 1<=b && b<=20);
    std::vector<Bloque> bloques(1<<b);
    for (Tipo r=0; r<bloques.size(); r++) {
        Tipo x=r, p=1;
        int w=0;
        for (int i=0; i<b; i++) {
            if (x&1) {
                x=3*x-1;
                w++;
                p*=3;
            }
            x/=2;
        }
        bloques[r]={x,p,w};
    }
    std::vector<std::pair<int,Tipo>> lista;
    #pragma omp parallel for schedule(static)
    for (Tipo m=3; m<=n; m+=2) {
        Grande z=m;
        int peso=0;
        for (int l=0; peso<=k && l-peso<=e; l+=b) {
            auto f=bloques[Tipo(z)&(bloques.size()-1)];
            assert((z>>(127-b))==0);
            Grande fin=(z>>b)*f.pendiente+f.salida;
            if (fin<=2) {
                for (int i=0; i<=b; i++) {
                    if (z==2) {
                        if (peso==k && l+i-peso<=e) {
                            #pragma omp critical
                            lista.emplace_back(l+i-peso,m);
                        }
                        break;
                    }
                    if (z&1) {
                        z=3*z-1;
                        peso++;
                    }
                    z/=2;
                }
                break;
            }
            z=fin;
            peso+=f.peso;
        }
    }
    std::sort(lista.begin(),lista.end());
    std::cout<<"pares,m\n";
    for (auto par:lista) std::cout<<par.first<<','<<par.second<<'\n';
}
