// Cada lado se prolonga en la misma red inicial. Se para al tocar un
// valor ya cubierto. Las hojas exteriores conservan su identidad.
#include "contraste_sumideros.hpp"
#include <map>

struct Ensayo {
    Comparar &c;
    int origen;
    std::unordered_map<Entero, int> visto;
    std::map<Entero, int> contactos;

    void visitar(Entero x, int i) {
        int v=c.tomar(x,-1);
        if (v>=0) {
            int m=c.raiz(v);
            if (m!=origen) contactos.try_emplace(2ULL*Entero(m),i);
            return;
        }
        if (!visto.emplace(x,i).second) return;
        if (x<2 || x>std::numeric_limits<Entero>::max()/4) throw std::logic_error("rango");
        bool hoja=true;
        if (!(x&1)) { visitar(x/2,i); hoja=false; }
        if (x%4==1) { visitar((3*x+1)/4,i); hoja=false; }
        if (x%3==2) { visitar((2*x-1)/3,i); hoja=false; }
        if (x&1) {
            Entero z=x+1;
            bool par=true;
            while (!(z&1)) {
                z/=2;
                par=!par;
            }
            if (z%4==(par ? 1u : 3u)) { visitar(x/2,i); hoja=false; }
        }
        if (hoja) contactos.try_emplace(2*x+1,i);
    }
};

int main(int argc,char **argv) {
    if (argc!=3) throw std::invalid_argument("altura incremento");
    int h=std::stoi(argv[1]), d=std::stoi(argv[2]);
    if (h<13 || h>21 || d<1 || d>10) throw std::invalid_argument("corte");
    int L=2<<h, H=6*h/5;
    Comparar c(h);
    std::vector<Entero> ultimos(2*L);
    for (int v=0;v<2*L;++v) {
        Entero x=inicio(v);
        for (int j=0;j<=H;++j) {
            c.recorrer<true>(x,v);
            x=paso(x);
        }
        ultimos[v]=x;
    }
    Ensayo e{c,0,{},{}};
    int emisores=0;
    for (int v=0;v<2*L;++v) {
        e.origen=c.raiz(v);
        e.visto.clear();
        e.contactos.clear();
        Entero x=ultimos[v];
        for (int j=1;j<=d;++j) {
            e.visitar(x,j);
            x=paso(x);
        }
        if (e.contactos.empty()) continue;
        if (!e.origen) throw std::logic_error("salida desde uno");
        ++emisores;
        std::cout<<v<<" "<<e.origen;
        for (auto [t,j]:e.contactos) std::cout<<" "<<t<<" "<<j;
        std::cout<<"\n";
    }
    if (!std::cout) throw std::runtime_error("escritura");
    std::cerr<<h<<" "<<d<<" "<<emisores<<"\n";
}
