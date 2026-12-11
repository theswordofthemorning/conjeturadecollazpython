// Reproduce los primeros 32 bits de cada cadena del piloto T176 de Ladin.
// La fuente pública pairmc.c fija el orden de bits, el calentamiento y la orientación.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <algorithm>

using U64 = std::uint64_t;
using I64 = std::int64_t;
constexpr int horizonte = 10000000;

U64 rotar(U64 x, int n) { return (x << n) | (x >> (64-n)); }

class BitsPiloto {
    U64 a, b, c, d, reserva = 0;
    int restantes = 0;

    U64 palabra() {
        U64 valor = rotar(b*5,7)*9;
        U64 temporal = b<<17;
        c ^= a;
        d ^= b;
        b ^= c;
        a ^= d;
        c ^= temporal;
        d = rotar(d,45);
        return valor;
    }

public:
    explicit BitsPiloto(U64 semilla) :
        a(semilla*0x9E3779B97F4A7C15ULL+1), b(semilla^0xD1B54A32D192ED03ULL),
        c(0x8CB92BA72F3D8DD7ULL), d(semilla*7+3) {
        for (int i=0; i<20; ++i) palabra();
    }

    int bit() {
        if (restantes==0) { reserva=palabra(); restantes=64; }
        int valor = static_cast<int>(reserva & 1);
        reserva >>= 1;
        --restantes;
        return valor;
    }

    void saltar(int cantidad) {
        if (cantidad<=restantes) {
            reserva = cantidad==64 ? 0 : reserva>>cantidad;
            restantes -= cantidad;
            return;
        }
        cantidad -= restantes;
        restantes=0;
        reserva=0;
        for (; cantidad>=64; cantidad-=64) palabra();
        if (cantidad>0) {
            reserva=palabra()>>cantidad;
            restantes=64-cantidad;
        }
    }
};

struct Muestra {
    I64 cuenta=0, suma=0, cuadrados=0, vivos=0, previos=0, prefijos=0;
};

int main(int argc, char** argv) {
    if (argc!=2) { std::cerr<<"Uso: leer_prefijos_ladin NUMERO_LOTE < run_i.txt\n"; return 2; }
    int lote = std::stoi(argv[1]);
    if (lote<1 || lote>16) return 2;
    BitsPiloto bits(1000+lote);
    std::array<I64,33> tres{};
    tres[0]=1;
    for (int j=1; j<=32; ++j) tres[j]=3*tres[j-1];
    int filas=0, llegadas_cortas=0, llegada, m4, m5, m6, total;
    std::array<Muestra,2> muestras{};
    while (std::cin >> llegada >> m4 >> m5 >> m6 >> total) {
        if (llegada!=-1 && (llegada<1 || llegada>horizonte)) return 1;
        int duracion = llegada<0 ? horizonte : llegada;
        int nivel=0, cobrado=0, encontro=0;
        I64 resto=1, x=0, y=1;
        int ox=0, oy=0;
        std::array<int,2> inicio{-1,-1}, salidas{};
        int fin = std::min(32,duracion);
        for (int t=1; t<=fin; ++t) {
            int bit = bits.bit();
            // Segundo cálculo: elegir el representante del cilindro cuya primera
            // órbita tiene el bit leído, y seguir ambas órbitas enteras.
            if (x%2!=bit) { x+=tres[ox]; y+=tres[oy]; }
            ox+=static_cast<int>(x%2);
            oy+=static_cast<int>(y%2);
            x=x%2 ? (3*x+1)/2 : x/2;
            y=y%2 ? (3*y+1)/2 : y/2;
            if (nivel==0 && resto%2) ++cobrado;
            if (resto%2==0) {
                if (bit) resto = nivel>=0 ? (3*resto+1-tres[nivel])/2
                                          : (3*resto+tres[-nivel]-1)/2;
                else resto/=2;
            } else if (nivel>=0 && !bit) { resto=(3*resto+1)/2; ++nivel; }
            else if (nivel>0) { resto=(resto-tres[nivel-1])/2; --nivel; }
            else if (nivel<0 && !bit) { resto=(resto+tres[-nivel-1])/2; ++nivel; }
            else { resto=(3*resto-1)/2; --nivel; }
            I64 canonico = nivel<0 ? -resto : resto;
            I64 afin = oy>=ox ? y-tres[oy-ox]*x : x-tres[ox-oy]*y;
            if (nivel!=oy-ox || canonico!=afin) throw std::runtime_error("Las dos órbitas discrepan");
            if (std::abs(nivel)==2 && (canonico==1 || canonico==-1)) {
                int i = canonico==1 ? 0 : 1;
                if (inicio[i]<0) { inicio[i]=t; salidas[i]=cobrado; }
            }
            if (nivel==0 && resto==0) { encontro=t; break; }
        }
        int esperada = llegada>=1 && llegada<=32 ? llegada : 0;
        if (encontro!=esperada || (encontro && (cobrado!=total || m4!=total || m5!=total || m6!=total)))
            throw std::runtime_error("La secuencia reconstruida discrepa del piloto en fila "+std::to_string(filas+1));
        bits.saltar(duracion-fin);
        ++filas;
        llegadas_cortas += encontro>0;
        for (int i=0; i<2; ++i) if (inicio[i]>=0) {
            auto &m = muestras[i];
            int residual = total-salidas[i];
            if (residual<0) return 1;
            I64 centrado = std::min(300,residual)-10;
            ++m.cuenta;
            m.suma += std::min(300,residual);
            m.cuadrados += centrado*centrado;
            m.vivos += llegada<0;
            m.previos += llegada<0 || llegada>horizonte-1024;
            m.prefijos += inicio[i];
        }
    }
    if (filas!=40000 || !std::cin.eof()) return 1;
    std::cout<<"lote "<<lote<<" "<<filas<<" "<<llegadas_cortas<<"\n";
    for (int i=0; i<2; ++i) {
        const auto &m=muestras[i];
        std::cout<<(i==0?1:-1)<<" "<<m.cuenta<<" "<<m.suma<<" "<<m.cuadrados<<" "
                 <<m.vivos<<" "<<m.previos<<" "<<m.prefijos<<"\n";
    }
}
