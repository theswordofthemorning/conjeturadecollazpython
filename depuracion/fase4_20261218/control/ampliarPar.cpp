// Reconstrucción de cada destino a partir del origen. Se ordenan todas
// las visitas con multiplicidad antes de consultar los intervalos.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>

using N = std::uint64_t;
using Paso = std::tuple<N,N,N>;

N mover(N z) {
    assert(z < (N(1) << 61));
    return z/2 + (z&1)*(z+1);
}

int main() {
    N r, a;
    std::cout << "padre,representante,exceso,pasos,cima\n";
    unsigned total = 0;
    while (std::cin >> r >> a) {
        ++total;
        N y = a, p = 1;
        for (N i=0; i<16; ++i) {
            if (y&1) p *= 3;
            y = mover(y);
        }
        assert(y > a && y < (N(1) << 44) && p > 65536);
        std::vector<Paso> entradas;
        N z = a;
        while (true) {
            assert(z < (N(1) << 35));
            if (z*p >= 65536*(y+1)) break;
            N u = z;
            for (N n=0; u!=1; ++n) {
                entradas.emplace_back(u,z,n);
                u = mover(u);
            }
            ++z;
        }
        assert(!entradas.empty());
        std::sort(entradas.begin(),entradas.end());
        N grande = std::get<0>(entradas.back());
        N aciertos = 0;
        for (N b=y+1, k=1; b-k<=grande; b*=3,k*=2) {
            assert(b < (N(1) << 62));
            auto it = std::lower_bound(entradas.begin(), entradas.end(), Paso{b-k,0,0});
            while (it != entradas.end() && std::get<0>(*it)<b) {
                assert(k==1 && *it==Paso(y,a,16));
                ++aciertos;
                ++it;
            }
        }
        assert(aciertos==1);
        std::cout << r << ',' << a << ',' << z-1-a << ',' << entradas.size()
                  << ',' << grande << '\n';
    }
    assert(total==6800);
}
