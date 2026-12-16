// Comparar las huellas de una sola pareja con todas las de índices menores.
// El primer recorrido conserva Rutas del censo original sin modificarlo.
#define main ejecutar_huellas
#include "huellas.cpp"
#undef main
#include <array>

struct Objetivo {
    std::unordered_set<N> x, y;
    std::array<unsigned char,65536> marca{};
    N menor=std::numeric_limits<N>::max();
    void incluir(N z, unsigned lado) {
        (lado==1 ? x : y).insert(z);
        marca[z%marca.size()]=1;
        menor=std::min(menor,z);
    }
    unsigned tocar(N z) const {
        if (!marca[z%marca.size()]) return 0;
        return (x.count(z)?1u:0u) | (y.count(z)?2u:0u);
    }
    unsigned completos(const Rutas& r) const {
        unsigned res=0;
        for (N z:r.huella) res|=tocar(z);
        return res;
    }
};

// En el segundo recorrido se ramifica sin almacenar los puntos ya visitados.
// Un subárbol desde z sólo puede terminar en valores de a lo sumo 2z+1.
namespace Directo {
N t(N z) { return (z>>1)+(z&1)*(z+1); }

template<class Visitar>
void descender(N z, N minimo, Visitar& visitar) {
    if (2*z+1<minimo) return;
    visitar(z);
    if (z%2) visitar(t(z));
    N v=z+1;
    unsigned r=0;
    while (!(v&1)) {
        ++r;
        v/=2;
    }
    bool arriba=((r%2 ? 3 : 1)*v)%4==3;
    if (arriba) visitar(2*z+1);
    if (z==1) return;
    if (!(z%2) || !arriba) descender(z/2,minimo,visitar);
    if (z%4==1) descender(t(t(z)),minimo,visitar);
    if (z%3==2) descender((2*z-1)/3,minimo,visitar);
}

template<class Visitar>
void recorrer(N z, int h, N minimo, Visitar visitar) {
    for (int i=0;i<=h;++i) {
        descender(z,minimo,visitar);
        z=t(z);
    }
}
}

Objetivo construir(N k, int h, bool completo) {
    Objetivo objetivo;
    for (unsigned lado:{1u,2u}) {
        N z=lado==1 ? 9*k+2 : 81*k+20;
        if (completo) {
            Rutas ruta;
            ruta.construir(z,h);
            for (N b:ruta.huella) objetivo.incluir(b,lado);
        } else {
            Directo::recorrer(z,h,1,[&](N b){objetivo.incluir(b,lado);});
        }
    }
    return objetivo;
}

int main(int argc, char** argv) try {
    if (argc!=4) throw std::invalid_argument("uso: contraste_quince k H completa|poda");
    N k=static_cast<N>(parametro(argv[1],134217727));
    int h=parametro(argv[2],31);
    std::string_view modo=argv[3];
    if (modo!="completa" && modo!="poda") throw std::invalid_argument("modo");
    bool completo=modo=="completa";
    const auto objetivo=construir(k,h,completo);
    N comunes=0, solo_x=0, solo_y=0, ambos=0, ninguno=0;
    for (N b:objetivo.x) comunes+=objetivo.y.count(b);
    #pragma omp parallel reduction(+:solo_x,solo_y,ambos,ninguno)
    {
        Rutas ruta;
        #pragma omp for schedule(dynamic,8192)
        for (N l=0;l<k;++l) {
            unsigned res=0;
            for (N z:{9*l+2,81*l+20}) {
                if (completo) {
                    ruta.construir(z,h);
                    res|=objetivo.completos(ruta);
                } else {
                    Directo::recorrer(z,h,objetivo.menor,[&](N b){res|=objetivo.tocar(b);});
                }
            }
            if (res==1) ++solo_x;
            else if (res==2) ++solo_y;
            else if (res==3) ++ambos;
            else ++ninguno;
        }
    }
    if (solo_x+solo_y+ambos+ninguno!=k) throw std::logic_error("conteo");
    std::cout<<k<<" "<<h<<" "<<objetivo.x.size()<<" "<<objetivo.y.size()<<" "
             <<comunes<<" "<<objetivo.menor<<" "<<solo_x<<" "<<solo_y<<" "
             <<ambos<<" "<<ninguno<<'\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
