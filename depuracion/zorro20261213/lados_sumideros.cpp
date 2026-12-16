// Enumerar cada lado en las componentes con mínimo elegido de la mitad superior.
// El encabezado es el prefijo de sumideros.cpp, hasta antes de main.
#include "sumideros.hpp"

int main(int argc,char **argv) {
    if (argc!=3) throw std::invalid_argument("h H");
    int h=std::stoi(argv[1]),H=std::stoi(argv[2]);
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    int L=2<<h;
    Calculo c(h);
    for (int v=0; v<2*L; ++v) {
        N a=valor(v);
        for (int i=0; i<=H; ++i) {
            c.bajar(a);
            a=t(a);
        }
    }
    c.resolver();
    for (int v=0; v<2*L; ++v) c.agregar(v);
    c.informe(h,H);
    for (int v=0; v<2*L; ++v) {
        const Datos &f=c.datos.at(c.raiz(v));
        if (f.primero>=L) std::cout<<v<<" "<<f.primero<<" "<<f.menor<<" "<<f.lados<<"\n";
    }
    if (!std::cout) throw std::runtime_error("escritura");
}
