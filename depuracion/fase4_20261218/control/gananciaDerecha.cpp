// Segunda prueba de las clases. Sólo se invierten los prefijos que
// llegan por primera vez a una ganancia mayor que 2^e o 3*2^e.
// La parte final se obtiene con el mapa 3m-1.
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using N=std::uint64_t;
using A=__uint128_t;
using Byte=unsigned char;
using namespace std;
constexpr array<N,5> padres={65535,262143,327679,458751,524287};

struct Cuenta {
    unsigned cifras;
    array<N,20> tres{};
    array<array<N,20>,40> inv{};
    array<vector<Byte>,5> marca;
    explicit Cuenta(unsigned a) : cifras(a) {
        tres[0]=1;
        for (unsigned k=1;k<tres.size();++k) tres[k]=tres[k-1]*3;
        for (unsigned k=0;k<tres.size();++k) {
            inv[0][k]=1;
            for (unsigned i=1;i<inv.size();++i) {
                N u=inv[i-1][k];
                inv[i][k]=(u+(u%2)*tres[k])/2;
            }
        }
        for (auto& fila:marca) fila.resize(tres[a]);
    }
    void entrar(unsigned lado, N m, unsigned e, unsigned p, unsigned l, N b, unsigned grado) {
        assert(p<tres.size() && e+l<40);
        N cima=1ULL<<(e+l);
        if (tres[p]>tres[lado]*cima) {
            // Integridad de (2^l*(3^lado*2^e*(X+1)-m)-b)/3^p.
            N a=(m<<l)+b;
            if (a%tres[lado]) return;
            N M=tres[p-lado];
            N x=(A(a/tres[lado])*inv[e+l][p-lado]+M-1)%M;
            N q=p-lado<2 ? 1 : M/9;
            if (q!=tres[grado]) return;
            N g=M/q;
            for (unsigned i=0;i<padres.size();++i) {
                N r=padres[i];
                if (x%g!=r%g) continue;
                N t=(A((x+M-r%M)/g)*inv[16][grado])%q;
                assert((r+589824*t)%M==x);
                marca[i][t]|=1U<<lado;
            }
            return;
        }
        unsigned tope=grado+2+lado;
        if (p==tope || (A(cima*tres[lado])<<(tope-p))>=tres[tope]) return;
        entrar(lado,m,e,p,l+1,2*b,grado);
        entrar(lado,m,e,p+1,l+1,2*b+tres[p],grado);
    }
    void contar() {
        for (unsigned a=0;a<=cifras;++a) {
            if (a>0) for (auto& fila:marca)
                for (N i=tres[a-1];i<tres[a];++i) fila[i]=fila[i-tres[a-1]];
            for (unsigned lado=0;lado<=1;++lado) {
                unsigned maximo=a+2+lado;
                for (unsigned e=0;(1ULL<<(e+maximo))*tres[lado]<tres[maximo];++e) {
                    for (N m=1;m<=(1ULL<<e);m+=2) {
                        N x=m;
                        unsigned h=0,j=0;
                        while (x!=1 && h<=e && j<=16) {
                            if (x%2) { ++j; x=(3*x-1)/2; }
                            else { ++h; x/=2; }
                        }
                        if (x==1 && h==e && j<=16) entrar(lado,m,e,0,0,0,a);
                    }
                }
            }
        }
    }
};

int main(int argc,char** argv) {
    assert(argc==3);
    unsigned a=stoul(argv[1]);
    assert(a<=14);
    Cuenta cuenta(a);
    cuenta.contar();
    ofstream clases(argv[2],ios::binary);
    for (auto& fila:cuenta.marca) clases.write(reinterpret_cast<char*>(fila.data()),fila.size());
    assert(clases);
}
