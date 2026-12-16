// Cruce por índice de los primeros contactos, cortes y decisiones del grafo.
// Un bosque por plazo. Por valor se conserva un representante que aparece
// lo antes posible y los mínimos registrados en todos los lados opuestos.
#include <cstdint>
#include <algorithm>
#include <vector>
#include <unordered_map>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <limits>
#include <string>

using Id = std::uint32_t;
using Valor = std::uint64_t;
constexpr Id no = std::numeric_limits<Id>::max();
constexpr Id ancho = 11;

struct Vertice {
    Id padre, minimo, tamano, primero;
};

class Bosque {
    std::vector<Vertice> v;
public:
    explicit Bosque(Id n) : v(n) {}
    void iniciar(Id i, Id menor) { v[i]={i,menor,1,i/2}; }
    Id raiz(Id i) {
        while (v[i].padre!=i) {
            v[i].padre=v[v[i].padre].padre;
            i=v[i].padre;
        }
        return i;
    }
    void unir(Id a, Id b) {
        a=raiz(a); b=raiz(b);
        if (a==b) return;
        if (v[a].tamano<v[b].tamano) std::swap(a,b);
        v[b].padre=a;
        v[a].tamano+=v[b].tamano;
        v[a].primero=std::min(v[a].primero,v[b].primero);
        v[a].minimo=std::min(v[a].minimo,v[b].minimo);
    }
    void inspeccion(Id k, Id H, Id a, Id b) {
        const auto& x=v[raiz(a)];
        const auto& y=v[raiz(b)];
        std::cout<<k<<" "<<H<<" "<<x.primero<<" "<<x.tamano<<" "<<x.minimo
                 <<" "<<y.primero<<" "<<y.tamano<<" "<<y.minimo<<" "<<(x.padre==y.padre)<<"\n";
    }
    bool cubierto(Id a, Id b, Id x) {
        a=raiz(a); b=raiz(b);
        return a==b || std::max(v[a].minimo,v[b].minimo)<x/12;
    }
};

struct Ficha {
    Id origen=no, fecha=no;
    Id menor[ancho];
    Ficha() { std::fill_n(menor,ancho,no); }
};

struct Lado {
    Valor sitio[51];
    Id minimo[51];
    Ficha* previo[51];
    Id contacto, opuesto, corte;
    void llenar(Id a, Id x, Id L, Id R) {
        Valor z=a;
        Id m=a;
        contacto=opuesto=corte=R+1;
        for (Id i=0;i<=R;++i) {
            sitio[i]=z;
            if (z<m) m=z;
            minimo[i]=m;
            if (m<x/12 && corte>R) corte=std::max(L,i);
            if (z>(std::numeric_limits<Valor>::max()-1)/3) throw std::overflow_error("T");
            z=z%2 ? (3*z+1)/2 : z/2;
        }
    }
};

void contar(Id h, Id L, Id R, const char* salida, const std::vector<Id>& muestras) {
    if (h<2 || h>21 || L>R || R-L>=ancho || R>50) throw std::invalid_argument("intervalo");
    Id n=1U<<h;
    std::vector<Bosque> red;
    red.reserve(R-L+1);
    for (Id H=L;H<=R;++H) red.emplace_back(4*n);
    std::unordered_map<Valor,Ficha> tabla;
    tabla.reserve(27*n);
    std::ofstream archivo(salida);
    archivo.exceptions(std::ios::badbit|std::ios::failbit);
    archivo<<"k contacto_x contacto_y opuesto_x opuesto_y corte_x corte_y directa grafo\n";
    Lado tramos[2];
    Id pendientes[ancho]={}, faltan[4]={};
    for (Id k=0;k<2*n;++k) {
        Id x=9*k+2, y=81*k+20;
        tramos[0].llenar(x,x,L,R);
        tramos[1].llenar(y,x,L,R);
        for (Id H=L;H<=R;++H)
            for (Id b=0;b<2;++b) red[H-L].iniciar(2*k+b,tramos[b].minimo[H]);
        for (Id b=0;b<2;++b) {
            Lado& c=tramos[b];
            bool completo=false;
            for (Id i=0;i<=R;++i) {
                Ficha& f=tabla[c.sitio[i]];
                c.previo[i]=&f;
                if (f.origen==no) continue;
                Id desde=std::max({L,i,f.fecha});
                if (!completo) {
                    for (Id H=desde;H<=R;++H) red[H-L].unir(2*k+b,f.origen);
                    c.contacto=std::min(c.contacto,desde);
                    // Si ya alcanzamos un prefijo con fecha menor o igual,
                    // ese mismo prefijo cubre la cola a todos los plazos.
                    if (f.fecha<=i) completo=true;
                }
                if (k>=n) {
                    for (Id H=desde;H<c.opuesto;++H)
                        if (f.menor[H-L]<x/12) c.opuesto=H;
                }
            }
        }
        Id directa=R+1;
        for (Id i=0;i<=R && i<directa;++i)
            for (Id j=0;j<=R && j<directa;++j)
                if (tramos[0].sitio[i]==tramos[1].sitio[j]) directa=std::max({L,i,j});
        Id grafo=R+1;
        for (Id H=L;H<=R;++H) {
            Bosque& g=red[H-L];
            if (k>=n && grafo>R && (H>=directa || g.cubierto(2*k,2*k+1,x))) grafo=H;
            if (k>=n && H<grafo) ++pendientes[H-L];
            if (std::binary_search(muestras.begin(),muestras.end(),k))
                g.inspeccion(k,H,2*k,2*k+1);
            g.unir(2*k,2*k+1);
        }
        if (k>=n && grafo>L) {
            const Lado& a=tramos[0];
            const Lado& b=tramos[1];
            ++faltan[(a.contacto>L)+2*(b.contacto>L)];
            if (a.opuesto<a.contacto || b.opuesto<b.contacto ||
                grafo>std::max(std::min(a.opuesto,a.corte),std::min(b.opuesto,b.corte)))
                throw std::logic_error("Fechas incompatibles");
            archivo<<k<<" "<<a.contacto<<" "<<b.contacto<<" "<<a.opuesto<<" "<<b.opuesto
                   <<" "<<a.corte<<" "<<b.corte<<" "<<directa<<" "<<grafo<<"\n";
        }
        for (Id b=0;b<2;++b) {
            Lado& c=tramos[b];
            const Lado& otro=tramos[1-b];
            for (Id i=0;i<=R;++i) {
                Ficha& f=*c.previo[i];
                if (i<f.fecha) { f.fecha=i; f.origen=2*k+b; }
                for (Id H=std::max(L,i);H<=R;++H)
                    f.menor[H-L]=std::min(f.menor[H-L],otro.minimo[H]);
            }
        }
    }
    std::cout<<"sitios "<<tabla.size()<<" separados sólo_x sólo_y ambos";
    for (auto t : faltan) std::cout<<" "<<t;
    std::cout<<"\n";
    for (Id H=L;H<=R;++H) std::cout<<h<<" "<<H<<" "<<pendientes[H-L]<<"\n";
}

int main(int argc,char** argv) {
    if (argc<5) return 1;
    std::vector<Id> muestras;
    for (int i=5;i<argc;++i) muestras.push_back(std::stoul(argv[i]));
    std::sort(muestras.begin(),muestras.end());
    contar(std::stoul(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),argv[4],muestras);
}
