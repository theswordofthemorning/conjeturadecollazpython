// Verificación independiente. Cada reloj completo es un vértice. Una
// coincidencia entre dos relojes se registra en el último índice de ambos.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Id = std::uint32_t;
using Valor = std::uint64_t;

struct Evento {
    Valor numero;
    Id reloj;
    bool operator<(const Evento& otro) const {
        if (numero==otro.numero) return reloj<otro.reloj;
        return numero<otro.numero;
    }
};

Id buscar(std::vector<Id>& p, Id u) {
    if (p[u]!=u) p[u]=buscar(p,p[u]);
    return p[u];
}

void enlazar(std::vector<Id>& p, std::vector<Id>& altura, std::vector<Valor>& minimos, Id i, Id j) {
    i=buscar(p,i);
    j=buscar(p,j);
    if (i==j) return;
    if (altura[i]<altura[j]) std::swap(i,j);
    if (altura[i]==altura[j]) ++altura[i];
    p[j]=i;
    minimos[i]=std::min(minimos[i],minimos[j]);
}

void contar(unsigned h, unsigned H) {
    if (h<1 || h>22 || H>50) throw std::invalid_argument("1≤h≤22, 0≤H≤50");
    const Id n=1U<<h, vertices=4*n;
    std::vector<Id> p(vertices), altura(vertices), numero(vertices), aristas(size_t(vertices)*(H+1));
    std::vector<Valor> minimos(vertices);
    std::vector<bool> previo(vertices);
    size_t distintos=0;
    {
        std::vector<Evento> lista;
        lista.reserve(aristas.size());
        for (Id i=0; i<vertices; ++i) {
            p[i]=i;
            Valor z=(i&1) ? 81*(i/2)+20 : 9*(i/2)+2;
            minimos[i]=z;
            for (unsigned t=0; t<=H; ++t) {
                lista.push_back({z,i});
                if (z<minimos[i]) minimos[i]=z;
                if (z>(std::numeric_limits<Valor>::max()-1)/3)
                    throw std::overflow_error("Se requieren enteros mayores");
                z=(z+(z&1)*(2*z+1))>>1;
            }
        }
        std::sort(lista.begin(),lista.end());
        Valor valor=0;
        Id anterior=0, primero=0;
        for (auto e : lista) {
            if (e.numero!=valor) {
                ++distintos;
                valor=e.numero;
                primero=anterior=e.reloj;
            } else if (e.reloj!=anterior) {
                Id i=e.reloj;
                if (numero[i]>H) throw std::logic_error("Demasiadas aristas");
                aristas[size_t(i)*(H+1)+numero[i]++]=anterior;
                if (primero/2<i/2) previo[i]=true;
                anterior=i;
            }
        }
    }
    Id unidos=0, ambos=0, corte=0, falta_x=0, falta_y=0, faltan_dos=0, separados=0;
    Id primero=0;
    for (Id k=0;k<2*n;++k) {
        Id a=2*k,b=a+1;
        for (Id i : {a,b})
            for (Id j=0; j<numero[i]; ++j)
                enlazar(p,altura,minimos,i,aristas[size_t(i)*(H+1)+j]);
        if (k>=n) {
            Id s=buscar(p,a),t=buscar(p,b);
            bool tocan=(s==t);
            Valor x=9*k+2;
            bool bajos=std::max(minimos[s],minimos[t])<x/12;
            unidos+=tocan;
            corte+=bajos;
            ambos+=tocan && bajos;
            if (!tocan && !bajos) {
                if (!primero) primero=k;
                if (!previo[a] && !previo[b]) ++faltan_dos;
                else if (!previo[a]) ++falta_x;
                else if (!previo[b]) ++falta_y;
                else ++separados;
            }
        }
        enlazar(p,altura,minimos,a,b);
    }
    std::cout<<"h "<<h<<" H "<<H<<" sitios "<<distintos<<" red "<<unidos<<" corte "<<corte
             <<" ambos "<<ambos<<" primero "<<primero<<" pendientes "<<n-unidos-corte+ambos<<"\n"
             <<"sin contacto sólo x "<<falta_x<<" sólo y "<<falta_y<<" ninguno "<<faltan_dos
             <<" contactos separados "<<separados<<std::endl;
}

int main(int argc, char** argv) {
    if (argc<3 || argc%2==0) {
        std::cerr<<"Uso: componentes_ordenadas altura reloj [altura reloj ...]\n";
        return 1;
    }
    for (int i=1; i<argc; i+=2) contar(std::stoul(argv[i]),std::stoul(argv[i+1]));
}
