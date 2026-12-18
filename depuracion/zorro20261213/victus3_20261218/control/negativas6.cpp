// Todas las longitudes de la racha después del paso 42 del piloto.
// Las cuentas de esta frontera no usan los códigos de las pruebas en Lean.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using N = uint64_t;
using E = __uint128_t;

constexpr N X = 5601506796893237ULL, A = 3206175906594816ULL;
constexpr N n = 1076885558738335ULL;
constexpr int trits = 34;

struct Frontera {
    array<N,80> completos{}, incompletos{};
    N igualdad = 0;
};

struct Cuenta {
    int corte, largo;
    array<N,80> negativos{};
    array<E,35> tres{};
    Frontera directa, desvios;

    Cuenta(int c,int l):corte(c),largo(l) {
        assert(60<=c && c<=73 && c-trits<=l && l<=52);
        tres[0]=1;
        for (int i=1;i<=trits;++i) tres[i]=tres[i-1]*3;
    }

    void visitar(Frontera &a,E valor,int e,int j) {
        assert(j+e<=corte && valor>0);
        E pendiente=tres[e]<<j;
        assert(pendiente>=A);
        if (pendiente==A) {
            assert(valor>=n);
            ++a.igualdad;
        }
        if (!e) {
            ++a.completos[j];
            if (j<=64) {
                cout<<"raiz,"<<j<<','<<N(valor>>64)<<','<<N(valor)
                    <<','<<(&a==&directa ? 0:1)<<'\n';
            }
            return;
        }
        if (valor%3==0) return;
        if (j+e==corte) {
            ++a.incompletos[e];
            return;
        }
        visitar(a,valor*2,e,j+1);
        if (valor%3==2) visitar(a,(valor*2-1)/3,e-1,j+1);
    }

    void negativas(N z,int r) {
        assert(z>1 && z%2==1 && z<=(N(1)<<r));
        ++negativos[r];
        if (r+trits<corte) visitar(desvios,(E(X+1)<<r)-z,trits,r);
        if (z%3==0) return;
        for (int b=(z%3==2);r+b<largo;b+=2) {
            N y=(z<<(b+1))+1;
            assert(y%3==0);
            negativas(y/3,r+b);
        }
    }

    void ejecutar() {
        visitar(directa,X,trits,0);
        for (int r=2;r<largo;r+=2) negativas(((N(1)<<(r+1))+1)/3,r);
        cout<<"cortes,"<<corte<<','<<largo<<"\nigualdad,"<<directa.igualdad<<','<<desvios.igualdad<<'\n';
        for (int j=0;j<largo;++j) cout<<"negativa,"<<j<<','<<negativos[j]<<'\n';
        for (int j=0;j<=corte;++j)
            cout<<"frontera,"<<j<<','<<directa.completos[j]<<','<<desvios.completos[j]
                <<','<<directa.incompletos[j]<<','<<desvios.incompletos[j]<<'\n';
    }
};

int main(int argc,char **argv) {
    if (argc!=3) return 2;
    Cuenta cuenta(stoi(argv[1]),stoi(argv[2]));
    cuenta.ejecutar();
}
