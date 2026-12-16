// Un sucesor por terminal, sin uniones de componentes.
// El dominio medido se comprueba acíclico durante el cálculo de los sumideros.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using N = std::uint64_t;

N t(N a) {
    if (a>std::numeric_limits<N>::max()/4) throw std::overflow_error("T");
    return a%2 ? (3*a+1)/2 : a/2;
}

N valor(int v) {
    return v%2 ? 81ULL*(v/2)+20 : 9ULL*(v/2)+2;
}

bool permiteV(N a) {
    int r=__builtin_ctzll(a+1);
    return ((a+1)>>r)%4==(r%2 ? 3u : 1u);
}

N elegir(N a) {
    while (a>1) {
        if (a%2==0) a/=2;
        else if (a%4==1) a=(3*a+1)/4;
        else if (a%3==2) a=(2*a-1)/3;
        else if (permiteV(a)) a/=2;
        else break;
    }
    return a;
}

// Codificación 2k para x y 2k+1 para y. El cero representa al terminal 1.
bool escogido(int v) {
    int k=v/2, r=k%8;
    if (v%2) return r==3 || r==5 || r==7;
    return !k || (k%9!=2 && (r==1 || r==5 || r==7));
}

struct Datos {
    N siguiente=0, raiz=0;
    int pasos=0;
    int menor=-1, lados=0, hojas=0, primero=-1;
};

struct Calculo {
    std::unordered_map<N,Datos> datos;
    std::unordered_set<N> altas;
    std::vector<bool> visto;
    N enlaces=0;
    explicit Calculo(int h) : visto(N(1)<<(h+8)) {}
    void bajar(N a) {
        if (a<visto.size()) {
            if (visto[a]) return;
            visto[a]=true;
        } else if (!altas.insert(a).second) return;
        if (a%24==17) {
            N n=a/24;
            N s=elegir(16*n+11), b=elegir(18*n+13);
            Datos &fila=datos[s];
            if (fila.siguiente) throw std::logic_error("dos orígenes con un terminal");
            fila.siguiente=b;
            ++enlaces;
        }
        bool fin=true;
        if (a>1 && (a%2==0 || permiteV(a))) {
            bajar(a/2);
            fin=false;
        }
        if (a>1 && a%4==1) {
            bajar((3*a+1)/4);
            fin=false;
        }
        if (a%3==2) {
            bajar((2*a-1)/3);
            fin=false;
        }
        if (fin) datos.try_emplace(a);
    }
    void resolver() {
        std::vector<N> pila;
        for (auto &par:datos) {
            N s=par.first;
            pila.clear();
            while (!datos.at(s).raiz) {
                Datos &f=datos.at(s);
                if (f.pasos<0) throw std::logic_error("ciclo de terminales");
                if (!f.siguiente) {
                    f.raiz=s;
                    break;
                }
                pila.push_back(s);
                f.pasos=-1;
                s=f.siguiente;
            }
            N r=datos.at(s).raiz;
            int j=datos.at(s).pasos;
            while (!pila.empty()) {
                Datos &g=datos.at(pila.back());
                pila.pop_back();
                g.raiz=r;
                g.pasos=++j;
            }
            ++datos.at(r).hojas;
        }
    }
    N raiz(int v) const { return datos.at(elegir(valor(v))).raiz; }
    void agregar(int v) {
        Datos &f=datos.at(raiz(v));
        if (!f.lados) f.menor=v;
        if (f.primero<0 && escogido(v)) f.primero=v;
        ++f.lados;
    }
    void informe(int h,int H) const {
        N total=0,solas=0,vacias=0;
        int maximo=0;
        for (const auto &par:datos) {
            const Datos &f=par.second;
            maximo=std::max(maximo,f.pasos);
            if (!f.siguiente) {
                ++total;
                if (!f.lados) ++vacias;
                if (f.lados==1) ++solas;
            }
        }
        if (vacias || total+enlaces!=datos.size()) throw std::logic_error("partición");
        std::cerr<<h<<" "<<H<<" "<<datos.size()<<" "<<enlaces<<" "<<total<<" "
                 <<solas<<" "<<maximo<<" "<<datos.at(1).lados<<"\n";
    }
};

// Para M(a), la reducción termina en b=16n+11. Si M falla se devuelve cero.
N fuente(N a) {
    while (a%16==3) a=6*(a/16)+1;
    if (a%32==23) a/=2;
    return a%16==11 ? elegir(a) : 0;
}

int main(int argc,char **argv) {
    if (argc!=6) throw std::invalid_argument("h H ventanas sin_descenso preferidos");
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
    std::ofstream preferidos(argv[5]);
    if (!preferidos) throw std::runtime_error("preferidos");
    std::ofstream faltan(argv[4]);
    if (!faltan) throw std::runtime_error("salida");
    for (int v=L; v<2*L; ++v) {
        const Datos &f=c.datos.at(c.raiz(v));
        if (f.primero==v)
            preferidos<<v<<" "<<f.menor<<" "<<f.lados<<" "<<f.hojas<<" "<<f.raiz<<"\n";
        if (f.menor/2==v/2) faltan<<v<<" "<<f.lados<<"\n";
    }
    std::ifstream entrada(argv[3]);
    if (!entrada) throw std::runtime_error("ventanas");
    int v,n,t0,t1,t2;
    N sitio;
    while (entrada>>v>>n>>t0>>t1>>t2>>sitio) {
        if (v<L || v>=2*L || n<0 || n>1024) throw std::runtime_error("fila");
        N r=c.raiz(v),a=valor(v),primera=0;
        const Datos &f=c.datos.at(r);
        int salida=-1;
        for (int i=1; i<=n; ++i) {
            N b=t(a);
            if (i>H && (i==t2 || salida<0)) {
                N s=fuente(a);
                if (i==t2) {
                    if (!s || b!=sitio) throw std::logic_error("fecha");
                    primera=s;
                }
                if (s==r && salida<0) salida=i;
            }
            a=b;
        }
        if (2*a+1>=9ULL*(v/2)+2) throw std::logic_error("corte");
        std::cout<<v<<" "<<r<<" "<<f.menor<<" "<<f.lados<<" "<<f.hojas<<" "
                 <<c.datos.at(elegir(valor(v))).pasos<<" "<<primera<<" "<<salida<<"\n";
    }
    if (!entrada.eof()) throw std::runtime_error("lectura");
}
