// Barrido del período de 27*2^20. Subir a lo sumo tres pasos desde cada
// sitio, sin usar la tabla de progresiones del visitante.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Valor = std::uint64_t;
constexpr Valor modulo = 1u<<20;

bool permitido(Valor k) {
    if (k%9==2 || k%9==8 || k%27==4 || k%27==15) return false;
    return k%16!=14 || k%27==7 || k%27==13 || k%27==22 || k%27==25;
}

int buscar(Valor z, Valor x, Valor y, int j, int mejor) {
    if (j>=mejor || z%3==0) return mejor;
    if ((z<x && z%9==2) || (z<y && z%81==20)) return j;
    if (j+1>=mejor) return mejor;
    mejor=buscar(2*z,x,y,j+1,mejor);
    return z%3==2 ? buscar((2*z-1)/3,x,y,j+1,mejor) : mejor;
}

int main(int argc, char** argv) {
    if (argc!=2) throw std::invalid_argument("archivo de restos binarios");
    std::ifstream archivo(argv[1]);
    std::vector<bool> esta(modulo);
    Valor r;
    while (archivo>>r) {
        if (r>=modulo || esta[r]) throw std::invalid_argument("resto inválido");
        esta[r]=true;
    }
    if (!archivo.eof()) throw std::invalid_argument("lectura de restos");
    std::array<Valor,5> cuenta{};
    for (Valor k=1; k<=27*modulo; ++k) {
        // x+1<2^28, veinte pasos multiplican a lo sumo por 2^20,
        // y cada preimagen añade a lo sumo un bit.
        Valor x=9*k+2, y=9*x+2, z=x;
        int mejor=4;
        for (int i=0; i<=20 && mejor>0; ++i) {
            mejor=buscar(z,x,y,0,mejor);
            z=z%2 ? (3*z+1)/2 : z/2;
        }
        if ((mejor==4)!=(esta[k%modulo] && permitido(k))) {
            std::cerr<<"Discrepancia en "<<k<<"\n";
            return 1;
        }
        ++cuenta[mejor];
    }
    std::cout<<"primera fecha j=0,1,2,3 y ausentes";
    for (auto n : cuenta) std::cout<<" "<<n;
    std::cout<<"\n";
    if (cuenta!=std::array<Valor,5>{28182312,1821,5643,22538,99238}) return 1;
}
