// Contraste con el grafo original. Los prefijos se expanden con todas
// las ramas. Después de H basta rastrear la presencia de hojas antiguas.
#include "sumideros.hpp"
#include <array>
#include <fstream>

N inicioR(N a) {
    while (a>1) {
        if (a%3==2) a=(2*a-1)/3;
        else if (a%2==0) a/=2;
        else if (a%4==1) a=(3*a+1)/4;
        else if (permiteV(a)) a/=2;
        else break;
    }
    return a;
}

N extremo(N a) {
    while (a>1) {
        if (a%2==0) a/=2;
        else if (a%4==1) a=(3*a+1)/4;
        else if (permiteV(a)) a/=2;
        else if (a%3==2) a=(2*a-1)/3;
        else break;
    }
    return a;
}

struct Huellas {
    const Calculo &red;
    N s;
    std::unordered_set<N> vistos, hojas;
    void abrir(N a) {
        if (!vistos.insert(a).second) return;
        if (!a || a>std::numeric_limits<N>::max()/4) throw std::overflow_error("abrir");
        bool terminal=true;
        if (a%3==2) { abrir((2*a-1)/3); terminal=false; }
        if (a>1 && a%4==1) { abrir((3*a+1)/4); terminal=false; }
        if (a>1 && (!(a&1) || permiteV(a))) { abrir(a/2); terminal=false; }
        if (terminal) hojas.insert(a);
    }
    bool antigua(N a) const {
        if (!a || a>std::numeric_limits<N>::max()/4) throw std::overflow_error("antigua");
        bool usado=a<red.visto.size() ? red.visto[a] : red.altas.count(a)>0;
        if (usado) return red.datos.at(elegir(a)).raiz==s;
        if (a%3==2 && antigua((2*a-1)/3)) return true;
        if (a>1 && a%4==1 && antigua((3*a+1)/4)) return true;
        return a>1 && (!(a&1) || permiteV(a)) && antigua(a/2);
    }
    bool dentro(N a) const {
        auto p=red.datos.find(a);
        return p!=red.datos.end() && p->second.raiz==s;
    }
};

int main(int argc,char **argv) {
    if (argc!=3) throw std::invalid_argument("altura grupos");
    int h=std::stoi(argv[1]);
    if (h<13 || h>21) throw std::invalid_argument("altura");
    std::ifstream grupos(argv[2]);
    if (!grupos) throw std::runtime_error("grupos");
    int L=2<<h,H=6*h/5;
    Calculo red(h);
    for (int v=0;v<2*L;++v) {
        N a=valor(v);
        for (int i=0;i<=H;++i) {
            red.bajar(a);
            a=t(a);
        }
    }
    red.resolver();
    for (int v=0;v<2*L;++v) red.agregar(v);
    red.informe(h,H);
    Huellas f{red,0,{},{}};
    for (int v=0;v<2*L;++v) {
        f.s=red.raiz(v);
        if (f.s==1) continue;
        int codigo;
        N raiz,siguiente;
        if (!(grupos>>codigo>>raiz>>siguiente) || codigo!=v || raiz!=f.s)
            throw std::runtime_error("grupo");
        N a=valor(v);
        f.vistos.clear();
        f.hojas.clear();
        f.abrir(a);
        N inicial=f.hojas.size(), primero=inicioR(a), ultimo=extremo(a), alPlazo=0;
        std::vector<N> orden;
        int fin=0,K=0,fisicas=0;
        for (int i=0;;++i) {
            if (i>1024) throw std::runtime_error("plazo");
            if (i>=2 && a%27==20) {
                N etiqueta=elegir(16*(a/27)+11);
                if (f.dentro(etiqueta)) {
                    if (K) throw std::runtime_error("reentrada");
                    orden.push_back(etiqueta);
                    if (etiqueta==f.s) K=i;
                } else if (!K) throw std::runtime_error("hueco");
                if (i<=H+2) ++fisicas;
            }
            if (i<=H) {
                f.abrir(a);
                if (i==H) alPlazo=extremo(a);
                fin=i;
            } else {
                if (i==H+1 && a!=siguiente) throw std::runtime_error("prefijo");
                if (f.antigua(a)) fin=i;
            }
            if (a==1) break;
            a=t(a);
        }
        if (fin+2!=K || f.hojas.size()>orden.size() || primero!=orden.front())
            throw std::runtime_error("extremos");
        for (std::size_t j=0;j<orden.size();++j) {
            if ((f.hojas.count(orden[j])>0)!=(j<f.hojas.size())) throw std::runtime_error("prefijo de visitas");
        }
        std::cout<<v<<" "<<f.s<<" "<<K<<" "<<inicial<<" "<<f.hojas.size()<<" "<<orden.size()<<" "
                 <<fisicas<<" "<<(ultimo==orden.at(inicial-1))<<" "<<(alPlazo==orden.at(f.hojas.size()-1))<<"\n";
    }
    int resto;
    if (grupos>>resto || !grupos.eof() || !std::cout) throw std::runtime_error("archivo");
}
