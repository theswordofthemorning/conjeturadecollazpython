// Qué valores reciben una visita ordinaria, con índice estrictamente menor que L.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

int main(int argc, char **argv) {
    if (argc!=3) throw std::invalid_argument("h H");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    using Entero=std::uint64_t;
    Entero L=Entero(2)<<h;
    std::vector<bool> marca(L<<8);
    std::unordered_set<Entero> altas;
    for (Entero l=0; l<L; ++l) {
        for (auto a : {9*l+2,81*l+20}) {
            for (int j=0; j<=H; ++j) {
                if (a<marca.size()) marca[a]=true;
                else altas.insert(a);
                a=a%2 ? (3*a+1)/2 : a/2;
            }
        }
    }
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Entero a;
    while (std::cin>>a) {
        if (a<marca.size() ? !marca[a] : !altas.count(a)) std::cout<<a<<"\n";
    }
    if (!std::cin.eof()) throw std::runtime_error("valor fuera del dominio");
}
