#include <fstream>
#include <array>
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
    Id reloj, paso;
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

void contar(unsigned h, unsigned L, unsigned R, const char* nombre) {
    if (h<2 || h>21 || L>R || R>50) throw std::invalid_argument("Límites");
    const Id n=1U<<h, vertices=4*n;
    std::vector<Evento> lista;
    lista.reserve(size_t(vertices)*(R+1));
    std::vector<Id> alturas(size_t(vertices)*(R-L+1));
    for (Id i=0;i<vertices;++i) {
        Valor z=(i&1) ? 81*(i/2)+20 : 9*(i/2)+2, menor=z;
        for (Id t=0;t<=R;++t) {
            lista.push_back({z,i,t});
            if (z<menor) menor=z;
            if (t>=L) alturas[size_t(t-L)*vertices+i]=menor;
            if (z>(std::numeric_limits<Valor>::max()-1)/3)
                throw std::overflow_error("Se requieren enteros mayores");
            z=(z+(z&1)*(2*z+1))>>1;
        }
    }
    std::sort(lista.begin(),lista.end());
    std::vector<std::array<Id,8>> fechas(n);
    for (auto& r : fechas) r.fill(R+1);
    for (Id H=L;H<=R;++H) {
        std::vector<Id> p(vertices), altura(vertices), numero(vertices), aristas(size_t(vertices)*(H+1));
        std::vector<Valor> minimos(vertices);
        Id* cotas=alturas.data()+size_t(H-L)*vertices;
        for (Id i=0;i<vertices;++i) {
            p[i]=i;
            minimos[i]=cotas[i];
        }
        Id exterior=0, anterior=0, primero=0, temporal=0;
        Valor valor=0;
        for (const auto& e:lista) {
            if (e.paso>H) continue;
            const Id i=e.reloj;
            if (e.numero!=valor) {
                valor=e.numero;
                primero=anterior=i;
                exterior=std::numeric_limits<Id>::max();
                temporal=cotas[i^1];
            } else if (i!=anterior) {
                if (numero[i]>H) throw std::logic_error("grado");
                aristas[size_t(i)*(H+1)+numero[i]++]=anterior;
                if (anterior/2!=i/2) {
                    exterior=std::min(exterior,temporal);
                    temporal=cotas[i^1];
                } else {
                    temporal=std::min(temporal,cotas[i^1]);
                    if (i>=2*n) {
                        auto& r=fechas[i/2-n];
                        r[6]=std::min(r[6],H);
                    }
                }
                if (i>=2*n && primero/2<i/2) {
                    auto& r=fechas[i/2-n];
                    r[i%2]=std::min(r[i%2],H);
                    if (12ULL*(1ULL+exterior)<=9*(i/2)+2) r[2+i%2]=std::min(r[2+i%2],H);
                }
                anterior=i;
            }
        }
        Id faltan=0;
        for (Id k=0;k<2*n;++k) {
            const Id a=2*k,b=a+1;
            for (Id i:{a,b})
                for (Id j=0;j<numero[i];++j)
                    enlazar(p,altura,minimos,i,aristas[size_t(i)*(H+1)+j]);
            if (k>=n) {
                auto& r=fechas[k-n];
                const Id s=buscar(p,a),t=buscar(p,b);
                for (Id i:{a,b})
                    if (12ULL*(1+cotas[i])<=9*k+2) r[4+i%2]=std::min(r[4+i%2],H);
                if (s==t || 12*(1+std::max(minimos[s],minimos[t]))<=9*k+2) r[7]=std::min(r[7],H);
                else ++faltan;
            }
            enlazar(p,altura,minimos,a,b);
        }
        std::cout<<H<<" "<<faltan<<std::endl;
    }
    std::ofstream archivo(nombre);
    archivo.exceptions(std::ios::badbit|std::ios::failbit);
    archivo<<"k contacto_x contacto_y opuesto_x opuesto_y corte_x corte_y directa grafo\n";
    for (Id k=n;k<2*n;++k) {
        auto& r=fechas[k-n];
        if (r[7]<=L) continue;
        archivo<<k;
        for (auto f:r) archivo<<" "<<f;
        archivo<<"\n";
    }
}
int main(int argc,char** argv) {
    if (argc!=5) return 1;
    contar(std::stoul(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),argv[4]);
}
