// Recuento independiente por los 2^27 restos y rachas máximas.
// Se detiene cada órbita en la primera visita a 1, con T abreviado.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using Entero = unsigned long long;
using Doble = unsigned __int128;
const unsigned ancho=27;
const unsigned base=1u<<ancho;
const unsigned tope=1u<<19;
unsigned duracion[tope];
Entero tres[40];

unsigned simple(Doble x) {
    unsigned d=0;
    while (x!=1) {
        if (x>(~Doble(0)-1)/3 || ++d>1024) std::abort();
        x=(x+(x&1)*(2*x+1))/2;
    }
    return d;
}

unsigned rachas(Entero x) {
    unsigned d=ancho;
    while (x>=tope) {
        if (d>1024) std::abort();
        const unsigned pares=__builtin_ctzll(x);
        d+=pares;
        x>>=pares;
        if (x<tope) break;
        if (x==~Entero(0)) return d+simple(x);
        const unsigned unos=__builtin_ctzll(x+1);
        if (unos>=40 || ((x+1) >> unos)>~Entero(0)/tres[unos]) return d+simple(x);
        x=((x+1)>>unos)*tres[unos]-1;
        d+=unos;
    }
    return d+duracion[x];
}

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    const int h=std::atoi(argv[1]), hilos=std::atoi(argv[2]);
    if (h<27 || h>42 || hilos<1 || hilos>12) return 2;
    const Entero inicio=std::strtoull(argv[3],nullptr,10);
    if (inicio<(1u<<20) || inicio>=(Entero(3)<<h)) return 2;
    const Entero fin=Entero(3)<<h;
    for (unsigned i=1; i<tope; ++i) duracion[i]=simple(i);
    tres[0]=1;
    for (unsigned i=1; i<40; ++i) tres[i]=tres[i-1]*3;
    unsigned maximo=0;
    Entero clases=0, total=0, suma=0, impares=0;
    #pragma omp parallel for num_threads(hilos) schedule(dynamic,1024) reduction(+:clases,total,suma,impares) reduction(max:maximo)
    for (unsigned r=0; r<base; ++r) {
        unsigned j=0, w=0;
        Entero y=r;
        do {
            if (y&1) {
                y=3*y+1;
                ++w;
            }
            y>>=1;
            ++j;
        } while (j<ancho && tres[w]>(1u<<j));
        if (j<ancho || tres[w]<=(1u<<ancho)) continue;
        ++clases;
        for (Entero x=r; x<fin; x+=base) {
            if (x<inicio) continue;
            const unsigned largo=rachas(y+(x>>ancho)*tres[w]);
            if (largo>1024) std::abort();
            ++total;
            suma+=largo;
            impares+=largo&1;
            maximo=std::max(maximo,largo);
        }
    }
    std::printf("h=%d inicio=%llu fin_exclusivo=%llu corte=%u clases=%llu\n",
                h,(unsigned long long)inicio,fin,ancho,clases);
    std::printf("probados=%llu plazo=%u suma=%llu fechas_impares=%llu\n",
                total,maximo,suma,impares);
}
