// Contraste directo de un periodo positivo completo y fechas de la franja h=20.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

int main(int argc, char** argv) {
    if (argc!=3) throw std::invalid_argument("restos fechas");
    constexpr std::uint32_t H=20, n=1u<<H;
    std::ifstream lista(argv[1]);
    if (!lista) throw std::invalid_argument("restos");
    std::ofstream fechas(argv[2]);
    fechas.exceptions(std::ios::badbit|std::ios::failbit);
    std::vector<bool> admitido(n);
    std::uint32_t r, total=0;
    while (lista>>r) {
        if (r>=n || admitido[r]) throw std::invalid_argument("resto");
        admitido[r]=true;
    }
    if (!lista.eof()) throw std::invalid_argument("entrada");
    std::array<std::uint32_t,H+2> cuenta{};
    for (std::uint32_t k=1; k<=9*n; ++k) {
        std::uint64_t x=9*k+2, y=81*k+20, z=x;
        std::uint32_t i=0;
        for (;i<=H;++i) {
            if ((z%9==2 && z<x) || (z%81==20 && z<y)) break;
            if (z>(UINT64_MAX-1)/3) throw std::overflow_error("T");
            z=z%2 ? (3*z+1)/2 : z/2;
        }
        if ((i>H)!=(admitido[k%n] && k%9!=2)) throw std::logic_error("visita");
        if (i>H) ++total;
        if (n<=k && k<2*n) {
            ++cuenta[i];
            fechas<<i<<"\n";
        }
    }
    std::cout<<"periodo "<<9*n<<" sin visita "<<total<<"\n";
    std::cout<<"franja h=20, primera visita 0 a 20 y exceso";
    for (auto c : cuenta) std::cout<<" "<<c;
    std::cout<<"\n";
}
