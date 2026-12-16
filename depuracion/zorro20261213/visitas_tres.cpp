// Inversión directa. Cada impar adicional decide la siguiente cifra de t.
// El índice de la máscara es (n mod 3^K)/9, no el parámetro t local.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using N = std::uint64_t;
using Fila = std::vector<unsigned char>;
constexpr N M = 9 << 16;
N pot[25];
int K, fin;
Fila base[9], marcas;

void invertir(N n, N x, int j, int e, unsigned tipo, Fila& fila) {
    const int r=std::max(0,-e);
    const N paso=M*pot[r], pendiente=pot[std::max(e,0)]<<j;
    assert(x>0 && x<pendiente && n<paso);
    if (pendiente<=paso) {
        if (x<n) {
            for (N b=(n/9)%pot[r];b<fila.size();b+=pot[r]) fila[b]|=tipo;
            return;
        }
        // Ningún cruce estricto da un representante no menor.
        assert(pendiente==paso);
    }
    if (j+e+K-2>fin || r==K-2) return;
    if (e>0) {
        if (x%3==0) return;
        if (x%3==2) invertir(n,(2*x-1)/3,j+1,e-1,tipo,fila);
    } else {
        N a=0;
        while ((x+a*pendiente)%3!=2) ++a;
        assert(a<3);
        invertir(n+a*paso,(2*(x+a*pendiente)-1)/3,j+1,e-1,tipo,fila);
    }
    if (j+e+K-2<fin) invertir(n,2*x,j+1,e,tipo,fila);
}

int main(int argc, char** argv) {
    assert(argc==2);
    K=std::atoi(argv[1]);
    assert(K>=4 && K<=16);
    pot[0]=1;
    for (int i=1;i<25;++i) pot[i]=3*pot[i-1];
    fin=16;
    while ((N(1)<<(fin-15))<pot[K]) ++fin;
    N r;
    int filas=0;
    while (std::cin>>r) {
        assert(0<r && r<M);
        N x=r;
        int w=0;
        for (int i=1;i<=16;++i) {
            w+=x%2;
            x=x%2 ? (3*x+1)/2 : x/2;
            assert(pot[w]>=(N(1)<<i));
        }
        assert(x%3!=0);
        Fila& f=base[r%9];
        if (f.empty()) {
            f.resize(pot[K-2]);
            invertir(r,r,16,2,1,f);
            invertir(r,3*r+2,16,3,1,f);
        }
        marcas=f;
        invertir(r,x,0,w+2,2,marcas);
        invertir(r,x/3,0,w+1,4,marcas);
        invertir(r,3*x+x%3,0,w+3,8,marcas);
        N antiguas=0, centro=0, lados=0;
        for (auto a:marcas) {
            antiguas+=a&1;
            centro+=((a&3)==2);
            lados+=(a==12);
        }
        std::cout<<r<<' '<<antiguas<<' '<<centro<<' '<<lados<<'\n';
        if (++filas%500==0) std::cerr<<filas<<'\n';
    }
    assert(filas>0);
}
