// Mismo motor de flechas. Sólo consultar las fuentes de los caminos pedidos.
#include "sumideros.hpp"

int main(int argc, char **argv) {
    if (argc!=3) throw std::invalid_argument("h H");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    if (h<13 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    Calculo red(h);
    for (int v=0; v<(4<<h); ++v) {
        N a=valor(v);
        for (int i=0; i<=H; ++i) {
            red.bajar(a);
            a=t(a);
        }
    }
    N s, fin;
    while (std::cin>>s) {
        if (!(std::cin>>fin)) throw std::runtime_error("falta el extremo");
        auto i=red.datos.find(s);
        if (i==red.datos.end() || !i->second.siguiente) std::cout<<s<<"\n";
        else if (i->second.siguiente!=fin) throw std::logic_error("otro selector");
    }
    if (!std::cout || !std::cin.eof()) throw std::runtime_error("tabla");
}
