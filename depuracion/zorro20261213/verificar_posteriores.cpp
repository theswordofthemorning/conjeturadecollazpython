// Control independiente. Recalcular cada representante por T y deshacer
// su visitante por bloques de pares finales precedidos de un impar.
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Natural = std::uint64_t;
using Ancho = __uint128_t;
Natural potencia[36];

int buscar(Natural n, Natural y, int h, int j, int e, Ancho coste, Natural modulo) {
    if (coste <= modulo && y < n) return 2;
    int resultado = coste < modulo;
    if (!e || y%3 == 0) return resultado;
    // Una duplicación sola no mejora ni el valor ni el coste.
    // Con p pares finales, el último impar existe si 2^(p+1)*y = 1 mod 3.
    for (int p=(y%3==1); j+p+e<=h+3; p+=2) {
        Ancho doble = Ancho(y) << (p+1);
        assert(doble%3==1 && doble/3 < (Ancho(1)<<64));
        int ver = buscar(n, (doble-1)/3, h, j+p+1, e-1, (coste/3) << (p+1), modulo);
        if (ver == 2) return 2;
        if (ver) resultado = 1;
    }
    return resultado;
}

int main(int argc, char **argv) {
    assert(argc==2);
    int H = std::atoi(argv[1]);
    assert(H>=25 && H<=33);
    potencia[0]=1;
    for (int j=1; j<36; ++j) potencia[j]=3*potencia[j-1];
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Natural r;
    int filas=0;
    while (std::cin>>r) {
        Natural total[35][35]{}, previas[35][35]{}, todas[35][35]{}, cola[35][35]{};
        for (int h=16; h<=H; ++h) {
            Natural modulo=Natural(9)<<h;
            for (Natural n=r; n<modulo; n+=589824) {
                Natural x=n;
                int w=0;
                bool viva=true;
                for (int i=1; i<=h; ++i) {
                    if (x&1) {
                        assert(Ancho(3)*x+1 < (Ancho(1)<<64));
                        x=3*x+1;
                        ++w;
                    }
                    x>>=1;
                    if (potencia[w]<(Natural(1)<<i)) {
                        viva=false;
                        break;
                    }
                }
                if (!viva) continue;
                ++total[h][w];
                int estado=buscar(n,x,h,0,w+2,potencia[w+2],modulo);
                todas[h][w]+=estado==2;
                cola[h][w]+=estado==1;
            }
            for (int w=1; w<=h; ++w) {
                if (!total[h][w]) continue;
                previas[h][w]=h<=25 ? todas[h][w] : previas[h-1][w]+previas[h-1][w-1];
                Natural heredadas=todas[h-1][w]+todas[h-1][w-1];
                assert(todas[h][w]>=heredadas);
                std::cout<<r<<' '<<h<<' '<<w<<' '<<total[h][w]<<' '<<previas[h][w]<<' '
                         <<todas[h][w]<<' '<<todas[h][w]-heredadas<<' '<<cola[h][w]<<'\n';
            }
        }
        if (++filas%500==0) std::cerr<<filas<<'\n';
    }
    assert(filas==6800);
}
