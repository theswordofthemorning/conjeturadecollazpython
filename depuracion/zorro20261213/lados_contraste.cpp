// Enumeración independiente por intersección de los nodos visitados.
// El encabezado es el prefijo de contraste_sumideros.cpp, hasta antes de main.
#include "contraste_sumideros.hpp"

int main(int argc,char **argv) {
    if (argc!=3) throw std::invalid_argument("h H");
    int h=std::stoi(argv[1]),H=std::stoi(argv[2]);
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    int L=2<<h;
    Comparar c(h);
    for (int v=0; v<2*L; ++v) {
        Entero a=inicio(v);
        for (int i=0; i<=H; ++i) {
            c.recorrer<true>(a,v);
            a=paso(a);
        }
    }
    std::vector<int> minimo(2*L,2*L);
    for (int l=0; l<9*L; ++l) {
        if (l && (!(l&1) || l%8==3)) continue;
        int v=(l%9==2) ? 2*(l/9)+1 : 2*l;
        if (v>=2*L) continue;
        int m=c.raiz(v);
        minimo[m]=std::min(minimo[m],v);
    }
    for (int v=0; v<2*L; ++v) ++c.cuenta[c.raiz(v)];
    for (int v=0; v<2*L; ++v) {
        int m=c.raiz(v), u=minimo[m];
        if (u>=L && u<2*L) std::cout<<v<<" "<<u<<" "<<m<<" "<<c.cuenta[m]<<"\n";
    }
    if (!std::cout) throw std::runtime_error("escritura");
}
