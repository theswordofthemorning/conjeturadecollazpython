// Comprobar por la dirección opuesta las primeras llegadas a -1 con <24 pares.
// Se almacena z positivo en lugar de -z. Tras 88 impares sería imposible
// tener z_inicial <= 2^23 (5/6)^88 y z_inicial>1.
#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
    using Grande = __uint128_t;
    for (unsigned z=3; z<(1u<<23); z+=2) {
        Grande x=z;
        int i=0, r=0;
        while (x>1 && i<88 && r<24) {
            if (x%2) { x=(3*x-1)/2; ++i; }
            else { x/=2; ++r; }
        }
        if (x==1 && r<24) {
            assert(i<88 && z<=(1u<<r));
            std::cout<<z<<' '<<i<<' '<<r<<'\n';
        }
    }
}
