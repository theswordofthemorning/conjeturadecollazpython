// Componentes ordinarias por coincidencia de cualquier nodo de bajada.
// Para cada fecha del tramo de control se pregunta si queda una hoja fuera.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Entero=std::uint64_t;
struct Comparar {
    std::vector<int> tabla,padre,cuenta;
    std::unordered_map<Entero,int> exceso;
    explicit Comparar(int h) : tabla(Entero(1)<<(h+8),-1), padre(4<<h), cuenta(4<<h) {
        std::iota(padre.begin(),padre.end(),0);
    }
    int raiz(int v) {
        while (padre[v]!=v) {
            padre[v]=padre[padre[v]];
            v=padre[v];
        }
        return v;
    }
    int tomar(Entero a,int v) {
        if (a<tabla.size()) {
            int p=tabla[a];
            if (p<0) tabla[a]=v;
            return p;
        }
        if (v<0) {
            auto i=exceso.find(a);
            return i==exceso.end() ? -1 : i->second;
        }
        auto [it,nueva]=exceso.emplace(a,v);
        return nueva ? -1 : it->second;
    }
    // Al insertar, toda rama termina registrada. En una consulta,
    // una hoja sin registrar pertenece al exterior.
    template <bool insertar>
    bool recorrer(Entero a,int v) {
        int p=tomar(a, insertar ? v : -1);
        if (p>=0) {
            if constexpr (insertar) {
                int x=raiz(v), y=raiz(p);
                padre[std::max(x,y)]=std::min(x,y);
                return true;
            }
            return raiz(p)==v;
        }
        if (a==1) return insertar;
        bool hay=false;
        if (a%3==2) {
            hay=true;
            if (!recorrer<insertar>((2*a-1)/3,v)) return false;
        }
        if (!(a&1)) return recorrer<insertar>(a>>1,v);
        if ((a&3)==1) {
            hay=true;
            if (!recorrer<insertar>((3*a+1)/4,v)) return false;
        }
        int signo=1;
        Entero u=a+1;
        while (!(u&1)) {
            u>>=1;
            signo=4-signo;
        }
        if ((u&3)==Entero(signo)) return recorrer<insertar>(a>>1,v);
        return insertar || hay;
    }
};

Entero inicio(int v) {
    Entero x=9ULL*(v/2)+2;
    return v%2 ? 9*x+2 : x;
}

Entero paso(Entero a) {
    if (a>std::numeric_limits<Entero>::max()/8) throw std::overflow_error("T");
    return (a+(a&1)*(2*a+1))>>1;
}

int main(int argc,char **argv) {
    if (argc!=5) throw std::invalid_argument("h H ventanas preferidos");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    int L=2<<h;
    Comparar c(h);
    for (int v=0; v<2*L; ++v) {
        Entero a=inicio(v);
        for (int j=0; j<=H; ++j) {
            c.recorrer<true>(a,v);
            a=paso(a);
        }
    }
    int componentes=0,solos=0;
    for (int v=0; v<2*L; ++v) {
        if (!c.cuenta[c.raiz(v)]++) ++componentes;
    }
    for (int n:c.cuenta) if (n==1) ++solos;
    std::cerr<<h<<" "<<H<<" "<<componentes<<" "<<solos<<" "<<c.cuenta[0]<<"\n";
    // Se recorren los índices izquierdos l de las etiquetas distinguidas.
    // Si l es 2 módulo 9, se usa y de (l-2)/9 incluso cuando l<L.
    std::vector<int> minimo(2*L,2*L);
    for (int l=0; l<9*L; ++l) {
        if (l && (!(l&1) || l%8==3)) continue;
        int v=(l%9==2) ? 2*(l/9)+1 : 2*l;
        if (v>=2*L) continue;
        int m=c.raiz(v);
        minimo[m]=std::min(minimo[m],v);
    }
    std::ofstream preferidos(argv[4]);
    if (!preferidos) throw std::runtime_error("preferidos");
    for (int v=L; v<2*L; ++v) {
        int m=c.raiz(v);
        if (minimo[m]==v) preferidos<<v<<" "<<m<<" "<<c.cuenta[m]<<"\n";
    }
    std::ifstream entrada(argv[3]);
    if (!entrada) throw std::runtime_error("ventanas");
    int v,n,t0,t1,t2;
    Entero b;
    while (entrada>>v>>n>>t0>>t1>>t2>>b) {
        if (v<L || v>=2*L || n<0 || n>1024) throw std::runtime_error("fila");
        Entero a=inicio(v);
        int m=c.raiz(v),j=-1;
        for (int i=0; i<=n; ++i) {
            if (!c.recorrer<false>(a,m)) {
                j=i;
                break;
            }
            a=paso(a);
        }
        bool presente=b && c.tomar(b,-1)>=0;
        bool atajo=false;
        if (b) {
            if (b>std::numeric_limits<Entero>::max()/16) throw std::overflow_error("reducción");
            Entero a0=(2*b-1)/3, z=5*a0+1;
            while (z%16==0) z=3*(z/8);
            if ((z-1)%5) throw std::logic_error("invariante");
            Entero w=(z-1)/5;
            if (w%32==23) w=(w-1)/2;
            if (w%16!=11) throw std::logic_error("novedad");
            atajo=c.tomar((3*w+1)/2,-1)>=0;
        }
        std::cout<<v<<" "<<m<<" "<<c.cuenta[m]<<" "<<j<<" "<<presente<<" "<<atajo<<"\n";
    }
    if (!entrada.eof()) throw std::runtime_error("lectura");
}
