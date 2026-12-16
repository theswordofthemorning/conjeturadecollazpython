// Control por peso de los bits consumidos. En la primera etapa una
// máscara recoge los pesos de entrada que permiten visitar algún lado.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>
#include <omp.h>
using Entero=std::uint64_t;
using Ancho=__uint128_t;
constexpr unsigned ancho=10, modulo=1u<<ancho;
struct Afin {
    unsigned pendiente, valor, peso;
};
std::array<Afin,modulo> datos;
struct Etapa {
    Entero umbral=0;
    std::vector<unsigned> fechas;
};
Etapa paso[8][401];
struct Grupo {
    unsigned base;
    std::array<Entero,modulo> mascara;
    std::vector<unsigned> fechas;
};
std::vector<Grupo> grupos;
Entero piso;
struct Cuenta {
    Entero origen=0;
    bool derecho=false;
    Entero visitas[9]{};
    Entero largas=0;
    bool error=false;
};

unsigned leer(std::string_view texto) {
    unsigned x;
    auto fin=texto.data()+texto.size();
    auto p=std::from_chars(texto.data(),fin,x);
    if (p.ptr!=fin || p.ec!=std::errc{}) throw std::invalid_argument("entero");
    return x;
}

void preparar(const char* ruta, unsigned h) {
    std::ifstream f(ruta);
    unsigned nivel, t, l;
    Entero umbral;
    if (!f) throw std::invalid_argument("archivo");
    while (f>>nivel) {
        if (!(f>>t>>umbral>>l) || nivel>=8 || t>400 || l==0 || l>400 ||
            paso[nivel][t].umbral || umbral<piso || umbral>=2*piso)
            throw std::invalid_argument("estado");
        auto& e=paso[nivel][t];
        e.umbral=umbral;
        for (unsigned i=0;i<l;++i) {
            unsigned j;
            if (!(f>>j) || j<6*h/5+4 || j>400-t || (i && j<=e.fechas.back()))
                throw std::invalid_argument("fecha");
            e.fechas.push_back(j);
        }
    }
    if (!f.eof() || !paso[0][0].umbral) throw std::invalid_argument("inicio");
    for (nivel=1;nivel<8;++nivel) for (t=0;t<=400;++t)
        for (auto j:paso[nivel-1][t].fechas)
            if (!paso[nivel][t+j].umbral) throw std::invalid_argument("estado ausente");

    unsigned r[401]{};
    // Se transmiten los residuos de las potencias en base 2^32, sin redondeos.
    std::array<unsigned,14> potencia{};
    potencia[0]=1;
    for (unsigned i=1;i<=252;++i) {
        Entero arrastre=0;
        for (auto& v:potencia) {
            arrastre+=3ull*v;
            v=unsigned(arrastre);
            arrastre>>=32;
        }
        unsigned j=0;
        for (unsigned d=0;d<potencia.size();++d)
            if (potencia[d]) j=32*d+32-unsigned(__builtin_clz(potencia[d]));
        if (j<=400) r[j]=i;
    }
    auto& primera=paso[0][0].fechas;
    unsigned inicio=(primera.front()-1)/ancho*ancho;
    for (unsigned i=inicio;i<primera.back();i+=ancho) {
        grupos.emplace_back();
        auto& g=grupos.back();
        g.base=i;
        g.mascara.fill(0);
        for (unsigned j:primera) if (i<j && j<=i+ancho) {
            if (!r[j]) throw std::invalid_argument("peso");
            g.fechas.push_back(j);
        }
    }
    for (unsigned u=0;u<modulo;++u) {
        unsigned v=u, p=1, cuenta=0;
        for (unsigned i=1;i<=ancho;++i) {
            unsigned impar=v&1;
            v=(v>>1)+impar*(v+1);
            p*=1+2*impar;
            cuenta+=impar;
            for (auto& g:grupos) {
                unsigned j=g.base+i;
                if (!std::binary_search(g.fechas.begin(),g.fechas.end(),j)) continue;
                if (cuenta>=2 && v%9!=2) continue;
                for (unsigned tipo:{0u,2u}) {
                    unsigned entrada=r[j]+tipo-cuenta;
                    g.mascara[u]|=Entero(1)<<(entrada%64);
                }
            }
        }
        datos[u]={p,v,cuenta};
    }
}

inline Ancho una(Ancho z, Cuenta& c) {
    if (z>((~Ancho(0))-1)/3) { c.error=true; return 0; }
    return (z>>1)+(z&1)*(z+1);
}

void evaluar(Ancho z, Entero k, unsigned nivel, unsigned tiempo, unsigned marca, Cuenta& c);

inline void probar(Ancho z, Entero k, unsigned nivel, unsigned tiempo, Cuenta& c) {
    if (z>81*k+20 || z<9*piso+2) return;
    Entero b=Entero(z);
    bool derecha=b>=81*piso+20;
    Entero divisor=derecha ? 81 : 9;
    Entero resto=derecha ? 20 : 2;
    Entero m=(b-resto)/divisor;
    if (m<piso || m>=k || divisor*m+resto!=b) return;
    if (nivel<8 && m<paso[nivel][tiempo].umbral) return;
    ++c.visitas[nivel];
    if (nivel==8) {
        #pragma omp critical(testigo)
        std::cerr<<"ocho desde "<<c.origen<<" "<<c.derecho<<" hasta "<<m<<" "<<tiempo<<"\n";
        return;
    }
    evaluar(b,m,nivel,tiempo,0,c);
}

void evaluar(Ancho z, Entero k, unsigned nivel, unsigned tiempo, unsigned marca, Cuenta& c) {
    const auto& e=paso[nivel][tiempo];
    for (unsigned j:e.fechas) {
        if (j<=marca) continue;
        while (marca+ancho<=j && z<(Ancho(1)<<120)) {
            auto t=datos[unsigned(z)%modulo];
            z=(z>>ancho)*t.pendiente+t.valor;
            marca+=ancho;
        }
        while (marca<j) {
            z=una(z,c);
            ++marca;
        }
        probar(z,k,nivel+1,tiempo+j,c);
    }
}

inline void origen(Entero k, bool lado, Cuenta& c) {
    c.origen=k;
    c.derecho=lado;
    Entero z=lado ? 81*k+20 : 9*k+2;
    unsigned peso=lado?2:0;
    for (unsigned i=0;i<grupos.front().base;i+=ancho) {
        if (z>=(Entero(1)<<58)) {
            ++c.largas;
            return evaluar(z,k,0,0,i,c);
        }
        auto t=datos[z%modulo];
        z=(z>>ancho)*t.pendiente+t.valor;
        peso+=t.peso;
    }
    for (const auto& g:grupos) {
        if (z>=(Entero(1)<<58)) {
            ++c.largas;
            return evaluar(z,k,0,0,g.base,c);
        }
        auto t=datos[z%modulo];
        if ((g.mascara[z%modulo]>>(peso%64))&1) {
            Entero x=z;
            unsigned i=g.base;
            for (unsigned j:g.fechas) {
                while (i<j) {
                    x=(x>>1)+(x&1)*(x+1);
                    ++i;
                }
                probar(x,k,1,j,c);
            }
        }
        z=(z>>ancho)*t.pendiente+t.valor;
        peso+=t.peso;
    }
}

int main(int argc, char** argv) try {
    if (argc!=5) throw std::invalid_argument("uso: ocho_paridades h plan parte partes");
    unsigned h=leer(argv[1]), parte=leer(argv[3]), partes=leer(argv[4]);
    if (h<20 || h>35 || parte>=partes || partes>65536) throw std::invalid_argument("rango");
    piso=Entero(1)<<h;
    preparar(argv[2],h);
    auto base=paso[0][0].umbral;
    Entero desde=base+(2*piso-base)*parte/partes;
    Entero hasta=base+(2*piso-base)*(parte+1)/partes;
    Cuenta total;
    #pragma omp parallel
    {
        Cuenta c;
        #pragma omp for schedule(dynamic,32768)
        for (Entero k=desde;k<hasta;++k) {
            origen(k,true,c);
            origen(k,false,c);
        }
        #pragma omp critical(fin)
        {
            for (unsigned d=1;d<=8;++d) total.visitas[d]+=c.visitas[d];
            total.largas+=c.largas;
            total.error=total.error || c.error;
        }
    }
    if (total.error) throw std::overflow_error("trayectoria");
    std::cout<<h<<" "<<desde<<" "<<hasta;
    for (int i=1;i<=8;++i) std::cout<<" "<<total.visitas[i];
    std::cout<<" "<<total.largas<<std::endl;
    return 0;
} catch (const std::exception& error) {
    std::cerr<<error.what()<<'\n';
    return 1;
}
