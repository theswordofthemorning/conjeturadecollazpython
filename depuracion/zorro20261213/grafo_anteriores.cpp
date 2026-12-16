// Cada índice se incorpora a la hipótesis sólo después de evaluar su consulta.
// Compilar con C++17. Los dos relojes se miden en pasos del atajo T.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Entero = std::uint64_t;
using Indice = std::uint32_t;
constexpr Indice ninguno = std::numeric_limits<Indice>::max();

struct Aparicion {
    Indice indice = ninguno;
    Indice opuesto[2] = {ninguno, ninguno};
};

class Componentes {
    std::vector<Indice> padre, minimo, tamano;
public:
    explicit Componentes(Indice n) : padre(n), minimo(n, ninguno), tamano(n, 1) {
        for (Indice i=0; i<n; ++i) padre[i] = i;
    }
    Indice raiz(Indice i) {
        while (padre[i] != i) {
            padre[i] = padre[padre[i]];
            i = padre[i];
        }
        return i;
    }
    void unir(Indice a, Indice b) {
        a = raiz(a);
        b = raiz(b);
        if (a == b) return;
        if (tamano[a] < tamano[b]) std::swap(a,b);
        padre[b] = a;
        tamano[a] += tamano[b];
        minimo[a] = std::min(minimo[a],minimo[b]);
    }
    Indice menor(Indice i) { return minimo[raiz(i)]; }
    void registrar(Indice i, Indice z) { minimo[i] = z; }
};

Entero paso(Entero x) {
    if (!(x & 1)) return x/2;
    if (x > (std::numeric_limits<Entero>::max()-1)/3)
        throw std::overflow_error("Fuera del intervalo de 64 bits");
    return (3*x+1)/2;
}

struct Camino {
    std::vector<Entero> sitios;
    Indice propio, unido;
    std::vector<Indice> contactos;
    explicit Camino(unsigned h) : sitios(h+1) { contactos.reserve(h+1); }
    void iniciar(Indice a) {
        sitios[0] = a;
        propio = a;
        for (size_t i=1; i<sitios.size(); ++i) {
            sitios[i] = paso(sitios[i-1]);
            if (sitios[i] < propio) propio = sitios[i];
        }
        unido = propio;
        contactos.clear();
    }
};

bool corte(Entero a, Entero x) { return 12*(a+1) <= x; }

Entero potencia(unsigned b, unsigned n) {
    Entero v=1;
    for (unsigned i=0; i<n; ++i) v *= b;
    return v;
}

std::pair<unsigned,Entero> separar(Entero a) {
    unsigned n=0;
    while (a%3==0) { a/=3; ++n; }
    return {n,a};
}

bool plantillas(Indice k) {
    auto [r,t] = separar(k);
    auto [e,v] = separar(1+(t << (2+2*r)));
    if (e>=3 && potencia(2,e-3+2*r)<=potencia(3,e-3+r) &&
        (v << (e+1))%27==7) return true;
    if (r<5) return false;
    auto [f,u] = separar(1+(t << (1+2*r)));
    return f==2*r-7 && (u << (2*r-1))%243==65;
}

bool anteriores(Indice k, unsigned h, bool bajo, bool otro, bool directa) {
    if (directa || (bajo && otro)) return true;
    auto [w,v] = separar(36*Entero(k)+9);
    if (w>=12 || k%128==68 || k%256==100 || (potencia(2,w-1)*v)%81==44 ||
        (w>=4 && (potencia(2,w)*v)%81==44)) return true;
    if (!otro) return false;
    if (k%27==15 || k%216==61 || k%216==85) return true;
    if (k%27!=4 && k%27!=7) return false;
    Entero z = k%27==4 ? 72*(k/27)+11 : 144*(k/27)+38;
    for (unsigned i=0; i<=h; ++i) {
        if (corte(z,9*k+2)) return true;
        z = paso(z);
    }
    return false;
}

template<class T>
bool comparten(const std::vector<T>& a, const std::vector<T>& b) {
    for (auto u : a) if (std::find(b.begin(),b.end(),u)!=b.end()) return true;
    return false;
}

void contar(unsigned h, unsigned reloj) {
    if (h<1 || h>22 || reloj>50) throw std::invalid_argument("1≤h≤22 y 0≤reloj≤50");
    const Indice n = 1U<<h;
    Componentes red(2*n);
    std::unordered_map<Entero,Aparicion> visitas;
    visitas.reserve(24*n);
    Camino a(reloj), b(reloj);
    Indice previo=0, extra=0, integral=0, por_red=0, por_base=0, ambos=0, sin_acceso=0;
    Indice primer_pendiente=ninguno, primer_nuevo=ninguno;
    std::array<Indice,3> entradas{};
    std::array<Indice,4> presencia{};
    for (Indice k=0; k<2*n; ++k) {
        const Indice x=9*k+2, y=81*k+20;
        a.iniciar(x);
        b.iniciar(y);
        if (k>=n) {
            for (Camino* c : {&a,&b}) {
                for (Entero z : c->sitios) {
                    auto it = visitas.find(z);
                    if (it==visitas.end()) continue;
                    Indice p = red.raiz(it->second.indice);
                    if (p>=k) throw std::logic_error("Consulta futura");
                    c->contactos.push_back(p);
                    c->unido = std::min(c->unido,red.menor(p));
                }
            }
            const bool directa=comparten(a.sitios,b.sitios);
            const bool bajo=corte(a.propio,x), otro=corte(b.propio,x);
            bool antes=anteriores(k,reloj,bajo,otro,directa);
            previo += antes;
            const bool plantilla=plantillas(k);
            bool agregado = !antes && plantilla && otro;
            extra += agregado;
            std::array<bool,4> recibe{};
            for (int lado=0; lado<2; ++lado) {
                auto it = visitas.find(lado ? y : x);
                if (it==visitas.end()) continue;
                for (int j=0; j<2; ++j)
                    recibe[2*lado+j]=corte(it->second.opuesto[j],x);
            }
            bool ingreso = (bajo || plantilla || recibe[0] || recibe[1]) &&
                           (otro || recibe[2] || recibe[3]);
            if (!antes && !agregado && ingreso) {
                ++entradas[otro ? 0 : bajo || plantilla ? 1 : 2];
                for (int j=0; j<4; ++j) presencia[j]+=recibe[j];
            }
            bool juntos=directa || comparten(a.contactos,b.contactos);
            bool base=corte(juntos ? std::min(a.unido,b.unido) : std::max(a.unido,b.unido),x);
            por_red += juntos;
            por_base += base;
            ambos += juntos && base;
            bool local = juntos || base;
            bool cubierto = antes || ingreso || local;
            integral += cubierto;
            if (local && !antes && !ingreso && primer_nuevo==ninguno) primer_nuevo=k;
            if (!cubierto && primer_pendiente==ninguno) primer_pendiente=k;
            if (!cubierto && (a.contactos.empty() || b.contactos.empty())) ++sin_acceso;
        }
        red.registrar(k,std::min(a.propio,b.propio));
        for (int j=0; j<2; ++j) {
            const Camino& origen = j ? b : a;
            Indice opuesto = j ? a.propio : b.propio;
            for (auto z : origen.sitios) {
                auto& v=visitas[z];
                if (v.indice==ninguno) v.indice=k;
                else red.unir(k,v.indice);
                v.opuesto[j]=std::min(v.opuesto[j],opuesto);
            }
        }
    }
    std::cout<<"h "<<h<<" reloj "<<reloj<<" sitios "<<visitas.size()<<" índices "<<n<<"\n";
    std::cout<<"anteriores "<<previo<<" plantillas "<<extra<<" entradas";
    for (auto c : entradas) std::cout<<" "<<c;
    std::cout<<" con_solapes";
    for (auto c : presencia) std::cout<<" "<<c;
    std::cout<<"\nred "<<por_red<<" corte_en_red "<<por_base<<" ambos "<<ambos
             <<" unión_grafo "<<por_red+por_base-ambos<<"\n";
    std::cout<<"unión_total "<<integral<<" pendientes "<<n-integral
             <<" sin_contacto_en_un_lado "<<sin_acceso<<" primero_nuevo "<<primer_nuevo
             <<" primero_pendiente "<<primer_pendiente<<"\n";
}

int main(int argc, char** argv) {
    if (argc<3 || argc%2==0) {
        std::cerr<<"Uso: grafo_anteriores altura reloj [altura reloj ...]\n";
        return 1;
    }
    for (int i=1; i<argc; i+=2) contar(std::stoul(argv[i]),std::stoul(argv[i+1]));
}
