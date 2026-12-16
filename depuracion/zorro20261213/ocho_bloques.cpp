// Búsqueda por bloques afines y por fecha acumulada. Compilar con -fopenmp.
// Cada hilo lleva su propio recuento. Si un valor se acerca al límite de
// los 64 bits, se termina ese tramo paso a paso con 128 bits y comprobaciones.
#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>
#include <omp.h>

using N = std::uint64_t;
using Largo = __uint128_t;
constexpr unsigned B = 11;
constexpr unsigned D = 1u<<B;
constexpr N limite = N(1)<<57;
static_assert((limite/D)*177147+177147 < std::numeric_limits<N>::max());

struct Salto { unsigned p, b; };
struct Entrada { unsigned p, b; N umbral; };
struct Plan { N minimo=0; std::vector<unsigned> fechas; };
struct Recuento {
    std::array<N,9> cantidad{};
    N grandes=0;
};
struct Bloque {
    unsigned inicio;
    std::vector<unsigned> fechas;
    std::array<Entrada,D> casos;
};

Salto tabla[B+1][D];
Plan plan[8][401];
std::vector<Bloque> bloques;
N n;
std::atomic_bool error{false};

N numero(std::string_view texto, N maximo) {
    N v;
    auto fin = texto.data()+texto.size();
    auto r = std::from_chars(texto.data(), fin, v);
    if (r.ec!=std::errc{} || r.ptr!=fin || v>maximo)
        throw std::invalid_argument("parámetro fuera de rango");
    return v;
}

void leer(const char* ruta, unsigned h) {
    std::ifstream archivo(ruta);
    if (!archivo) throw std::invalid_argument("plan ausente");
    unsigned i, t, cantidad;
    N minimo;
    while (archivo >> i) {
        if (!(archivo >> t >> minimo >> cantidad) || i>=8 || t>400 || cantidad==0 ||
            cantidad>400 || minimo<n || minimo>=2*n || plan[i][t].minimo)
            throw std::invalid_argument("estado del plan");
        auto& p=plan[i][t];
        p.minimo=minimo;
        p.fechas.resize(cantidad);
        unsigned previa=0;
        for (auto& j:p.fechas) {
            if (!(archivo>>j) || j>400-t || j<=previa || j<6*h/5+4)
                throw std::invalid_argument("duración");
            previa=j;
        }
    }
    if (!archivo.eof() || !plan[0][0].minimo) throw std::invalid_argument("plan incompleto");
    for (i=0; i<7; ++i) for (t=0; t<=400; ++t)
        for (unsigned j:plan[i][t].fechas)
            if (!plan[i+1][t+j].minimo) throw std::invalid_argument("falta una continuación");
}

void preparar(unsigned inicio) {
    for (unsigned i=0; i<=B; ++i) for (unsigned r=0; r<(1u<<i); ++r) {
        unsigned p=1, z=r;
        for (unsigned j=0; j<i; ++j) {
            if (z%2) {
                p *= 3;
                z = (3*z+1)/2;
            } else z /= 2;
        }
        tabla[i][r]={p,z};
    }
    const auto& fechas=plan[0][0].fechas;
    if (fechas.front()<=inicio) throw std::invalid_argument("inicio de bloque");
    for (unsigned a=inicio; a<fechas.back(); a+=B) {
        bloques.emplace_back();
        auto& g=bloques.back();
        g.inicio=a;
        for (unsigned j:fechas) if (a<j && j<=a+B) g.fechas.push_back(j);
        for (unsigned r=0; r<D; ++r) {
            N umbral=std::numeric_limits<N>::max();
            for (unsigned j:g.fechas) {
                unsigned i=j-a;
                auto [p,b]=tabla[i][r&((1u<<i)-1)];
                if (p>=9 && b%9!=2) continue;
                N minimo=((9*n+1-b)/p+1)<<i;
                umbral=std::min(umbral,minimo);
            }
            g.casos[r]={tabla[B][r].p,tabla[B][r].b,umbral};
        }
    }
}

// Precondiciones: z < 2^57 e i <= 11. Para i=11 el producto máximo
// es menor que 2^46·3^11; los pasos más cortos tienen menor crecimiento.
inline N mover(N z, unsigned i) {
    auto [p,b]=tabla[i][z&((1u<<i)-1)];
    return (z>>i)*p+b;
}

void seguir(N k, bool y, unsigned d, unsigned tiempo, Recuento& c);

inline void destino(N b, N k, unsigned d, unsigned tiempo, Recuento& c) {
    if (b%9!=2) return;
    N m=(b-2)/9;
    bool y=m>=k;
    if (y) {
        if (m%9!=2) return;
        m=(m-2)/9;
    }
    if (m<n || m>=k) return;
    if (d==8) {
        ++c.cantidad[8];
        #pragma omp critical(testigo)
        std::cerr << "octavo enlace " << k << " " << m << " " << tiempo << "\n";
        return;
    }
    if (m>=plan[d][tiempo].minimo) seguir(m,y,d,tiempo,c);
}

void grande(Largo z, N k, unsigned d, unsigned tiempo, unsigned v, Recuento& c) {
    ++c.grandes;
    for (unsigned j:plan[d][tiempo].fechas) {
        if (j<=v) continue;
        for (; v<j; ++v) {
            if (z>(~Largo(0)-1)/3) {
                error.store(true);
                return;
            }
            z=z%2 ? (3*z+1)/2 : z/2;
        }
        if (z<81*k+20) destino(N(z),k,d+1,tiempo+j,c);
    }
}

void seguir(N k, bool y, unsigned d, unsigned tiempo, Recuento& c) {
    ++c.cantidad[d];
    N z=y ? 81*k+20 : 9*k+2;
    unsigned v=0;
    for (unsigned j:plan[d][tiempo].fechas) {
        while (v+B<j) {
            if (z>=limite) return grande(z,k,d,tiempo,v,c);
            z=mover(z,B);
            v+=B;
        }
        if (z>=limite) return grande(z,k,d,tiempo,v,c);
        z=mover(z,j-v);
        v=j;
        destino(z,k,d+1,tiempo+j,c);
    }
}

template<unsigned inicio>
inline void recorrer(N z, N k, Recuento& c) {
    for (unsigned i=0; i<inicio; i+=B) {
        if (z>=limite) return grande(z,k,0,0,i,c);
        z=mover(z,std::min(B,inicio-i));
    }
    for (const auto& g:bloques) {
        if (z>=limite) return grande(z,k,0,0,g.inicio,c);
        auto e=g.casos[z&(D-1)];
        if (__builtin_expect(z>=e.umbral,0))
            for (unsigned j:g.fechas) destino(mover(z,j-g.inicio),k,1,j,c);
        z=(z>>B)*e.p+e.b;
    }
}

template<unsigned inicio>
void barrer(unsigned h, N desde, N hasta) {
    preparar(inicio);
    Recuento total;
    #pragma omp parallel
    {
        Recuento c;
        #pragma omp for schedule(dynamic,65536)
        for (N k=desde; k<hasta; ++k) {
            recorrer<inicio>(9*k+2,k,c);
            recorrer<inicio>(81*k+20,k,c);
        }
        #pragma omp critical(suma)
        {
            for (unsigned i=1; i<=8; ++i) total.cantidad[i]+=c.cantidad[i];
            total.grandes+=c.grandes;
        }
    }
    if (error.load()) throw std::overflow_error("trayectoria fuera de rango");
    std::cout << h << ' ' << desde << ' ' << hasta;
    for (unsigned i=1; i<=8; ++i) std::cout << ' ' << total.cantidad[i];
    std::cout << ' ' << total.grandes << std::endl;
}

int main(int argc, char** argv) try {
    if (argc!=5) throw std::invalid_argument("uso: ocho_bloques h plan parte partes");
    unsigned h=unsigned(numero(argv[1],35));
    if (h<20) throw std::invalid_argument("altura");
    n=N(1)<<h;
    leer(argv[2],h);
    N parte=numero(argv[3],65535), partes=numero(argv[4],65536);
    if (parte>=partes) throw std::invalid_argument("parte");
    N base=plan[0][0].minimo;
    N desde=base+(2*n-base)*parte/partes;
    N hasta=base+(2*n-base)*(parte+1)/partes;
    if (h==35) barrer<45>(h,desde,hasta);
    else if (h==34) barrer<43>(h,desde,hasta);
    else if (h>=31) barrer<42>(h,desde,hasta);
    else if (h>=29) barrer<39>(h,desde,hasta);
    else if (h>=27) barrer<36>(h,desde,hasta);
    else barrer<28>(h,desde,hasta);
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
