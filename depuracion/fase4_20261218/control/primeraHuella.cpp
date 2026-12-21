// Cotejo directo por el mapa con signo negativo hasta el primer 1.
#include <cassert>
#include <cstdint>
#include <iostream>

int main(int argc,char** argv) {
    assert(argc==2);
    unsigned E=std::stoul(argv[1]);
    assert(1<=E && E<=26);
    std::cout<<"m,e,j\n";
    for (unsigned m=1;m<=(1u<<(E-1));m+=2) {
        __uint128_t x=m;
        unsigned e=0,j=0;
        while (x!=1 && e<E && j<3*E) {
            if (x&1) {
                x=(3*x-1)/2;
                ++j;
            } else {
                x/=2;
                ++e;
            }
        }
        if (x==1 && e<E) {
            assert(m<=(1u<<e) && j<=3*e);
            std::cout<<m<<','<<e<<','<<j<<'\n';
        }
    }
}
