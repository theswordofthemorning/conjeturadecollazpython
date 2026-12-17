// Conservar cada terminal exterior, incluidos los distintos que ya
// estaban conectados a una misma componente antigua.
#include "sumideros.hpp"
#include <map>

struct Tipos {
    Calculo &red;
    N base;
    std::unordered_set<N> vistos;
    std::map<N, std::pair<int,int>> hojas;
    void recorrer(N a,int fecha) {
        if (!vistos.insert(a).second) return;
        if (!a || a>std::numeric_limits<N>::max()/4) throw std::overflow_error("bajadas");
        bool fin=true;
        if (a%3==2) { recorrer((2*a-1)/3,fecha); fin=false; }
        if (a>1 && a%4==1) { recorrer((3*a+1)/4,fecha); fin=false; }
        if (a>1 && (!(a&1) || permiteV(a))) { recorrer(a/2,fecha); fin=false; }
        if (!fin) return;
        auto it=red.datos.find(a);
        if (it==red.datos.end()) hojas.emplace(a,std::make_pair(-1,fecha));
        else if (it->second.raiz!=base)
            hojas.emplace(a,std::make_pair(red.datos.at(it->second.raiz).menor,fecha));
    }
    void consultar(N a,int fecha) {
        bool visto=a<red.visto.size() ? red.visto[a] : (red.altas.count(a)>0);
        if (visto && red.datos.at(elegir(a)).raiz==base) return;
        recorrer(a,fecha);
    }
};

int main(int argc,char **argv) {
    if (argc!=3) throw std::invalid_argument("altura incremento");
    int h=std::stoi(argv[1]), d=std::stoi(argv[2]);
    if (h<13 || h>21 || d<1 || d>10) throw std::invalid_argument("corte");
    int L=2<<h, H=h+h/5;
    Calculo red(h);
    std::vector<N> fecha(2*L);
    for (int v=0;v<2*L;++v) {
        N a=valor(v);
        for (int j=0;j<=H;++j) {
            red.bajar(a);
            a=t(a);
        }
        fecha[v]=a;
    }
    red.resolver();
    for (int v=0;v<2*L;++v) red.agregar(v);
    red.informe(h,H);
    Tipos tipos{red,0,{},{}};
    for (int v=0;v<2*L;++v) {
        tipos.base=red.raiz(v);
        tipos.vistos.clear();
        tipos.hojas.clear();
        N a=fecha[v];
        for (int i=1;i<=d;++i) {
            tipos.consultar(a,i);
            a=t(a);
        }
        if (tipos.hojas.empty()) continue;
        std::cout<<v<<" "<<red.datos.at(tipos.base).menor;
        for (auto [s,par]:tipos.hojas) std::cout<<" "<<s<<" "<<par.first<<" "<<par.second;
        std::cout<<"\n";
    }
    if (!std::cout) throw std::runtime_error("escritura");
}
