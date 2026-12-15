// Tritonas. Una máscara por x y por tope. No se enumeran potencias de dos
// por separado. Se sigue cada pareja de la misma banda en los tres cortes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Natural = unsigned __int128;
using Chico = uint64_t;
constexpr int bloque = 10;
constexpr int modulo = 1 << bloque;
struct Salto { Chico pendiente, fin; int peso; };
Salto saltos[bloque + 1][modulo];

void prepara() {
    for (int i = 0; i < modulo; ++i) {
        Chico a = i, m = 1;
        int p = 0;
        for (int h = 0; h <= bloque; ++h) {
            if (i < (1 << h)) saltos[h][i] = {m, a, p};
            if (a & 1) { a = 3*a+1; m *= 3; ++p; }
            a >>= 1;
        }
    }
}

template<class N>
inline bool alcanza(N x, int j, N b, int esperado = -1) {
    int p = 0;
    while (j) {
        // T^j x >= x/2^j. Para las bandas permitidas b*2^j cabe en N.
        if (x > (b << j)) return false;
        if (x >> (8*sizeof(N)-6)) {
            if constexpr (sizeof(N) == 8)
                return alcanza<Natural>(x, j, b, esperado < 0 ? -1 : esperado-p);
            // Aun en el caso extremo b*2^j < 2^124.
            if (x & 1) { x = 3*x+1; ++p; }
            x >>= 1;
            --j;
        } else {
            int h = std::min(j, bloque);
            const auto &s = saltos[h][x & ((1 << h)-1)];
            x = (x >> h)*s.pendiente+s.fin;
            p += s.peso;
            j -= h;
        }
        if (esperado >= 0 && p > esperado) return false;
    }
    return x == b && (esperado < 0 || p == esperado);
}

enum Evento { Adelanto=1, Empate=2, Firma=4, Corto=8, Limitado=16 };

template<class N>
struct Busqueda {
    N x, b;
    int h, p, q, flags = 0;
    void visita(N w, int j, int impares) {
        // Ningún candidato de la pareja es múltiplo de tres. Los
        // antecesores de uno de esos múltiplos son todos múltiplos.
        int r = w % 3;
        if (!r) return;
        if (r == 2) {
            if (j == h) {
                if (w < x) {
                    if (!(flags & Firma) && w%4 == 0 && impares == p && alcanza(w*3+2,j,b,q))
                        flags |= Empate | Firma;
                    if (!(flags & Empate) && alcanza(w*3+2,j,b)) flags |= Empate;
                }
                if (!(flags & Empate)) {
                    N z = (w-2)/3;
                    if (z < x && z%3 == 2 && alcanza(z,j,b)) flags |= Empate;
                }
            } else if (!(flags & Adelanto)) {
                N z = (w-2)/3;
                if (alcanza(w*3+2,j,b) || (z%3 == 2 && alcanza(z,j,b))) flags |= Adelanto;
            }
        }
        if (j == h || (flags & (Adelanto | Firma)) == (Adelanto | Firma)) return;
        // Para el empate al final, cada inversa impar disminuye w+1
        // por un factor 2/3. Si ya hay adelanto se puede acotar el árbol.
        if ((flags & Adelanto) && h-j<=bloque) {
            N cota = (flags & Empate) ? x : 3*x+2;
            if (w >> bloque >= cota) return;
            if ((w+1) >= ((cota*saltos[h-j][(1 << (h-j))-1].pendiente) >> (h-j))+1)
                return;
        }
        if (r == 2) visita((2*w-1)/3,j+1,impares+1);
        visita(2*w,j+1,impares);
    }
};

int clasifica(Chico x, Natural a, Natural b, int h, int p, int q) {
    int f;
    if (std::max(a,b) < (Natural(1) << (60-h))) {
        Busqueda<Chico> busca{x,Chico(b),h,p,q};
        busca.visita(Chico(a),0,0);
        f = busca.flags;
    } else {
        Busqueda<Natural> busca{x,b,h,p,q};
        busca.visita(a,0,0);
        f = busca.flags;
    }
    if (std::min(a,b)>2 && (f & Adelanto)) f |= Corto;
    return f;
}

using Tres = std::array<unsigned char,3>;
Tres calcula(Chico x, int H) {
    Natural a=x, b=3*x+2;
    int p=0, q=0, h=0, detenido=-1;
    Tres salida{};
    int i=0;
    for (int limite : {H,H+1,H+4}) {
        while (h<limite) {
            if (std::min(a,b)==1 && detenido<0)
                detenido=clasifica(x,a,b,h,p,q);
            if (a & 1) { a=3*a+1; ++p; }
            if (b & 1) { b=3*b+1; ++q; }
            a >>= 1; b >>= 1;
            ++h;
        }
        int actual=clasifica(x,a,b,h,p,q);
        if (detenido>=0)
            actual=(actual & (Firma|Corto)) | (detenido & (Adelanto|Empate)) | Limitado;
        salida[i++]=actual;
    }
    return salida;
}

Chico mezcla(Chico n) {
    // Permutación de 64 bits, usada sólo para escoger un sitio por estrato.
    n += 0x9e3779b97f4a7c15ULL;
    n = (n^(n>>30))*0xbf58476d1ce4e5b9ULL;
    n = (n^(n>>27))*0x94d049bb133111ebULL;
    return n^(n>>31);
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) {
        std::cerr << "Uso: bandas_fase3 H muestra_o_cero archivo [lista_de_x]\n";
        return 2;
    }
    int H=std::stoi(argv[1]);
    Chico muestra=std::stoull(argv[2]);
    if (H<3 || H>44) return 2;
    Chico base=Chico(1)<<H;
    Chico primero=base+(20-base%12)%12;
    Chico total=(2*base-1-primero)/12+1;
    Chico n=muestra ? muestra : total;
    std::vector<Chico> sitios;
    if (argc == 5) {
        if (muestra) return 2;
        std::ifstream lista(argv[4]);
        Chico x;
        while (lista >> x) {
            if (x < base || x >= 2*base || x%12 != 8 ||
                (!sitios.empty() && sitios.back() >= x)) return 2;
            sitios.push_back(x);
        }
        if (!lista.eof()) return 2;
        n = sitios.size();
    }
    if (!n || n>total || n>(1<<25)) return 2;
    prepara();
    std::vector<Tres> celdas(n);
    #pragma omp parallel for schedule(dynamic,32)
    for (Chico i=0; i<n; ++i) {
        Chico a=Natural(i)*total/n, b=Natural(i+1)*total/n;
        Chico indice=muestra ? a+mezcla((Chico(H)<<48)+i)%(b-a) : i;
        celdas[i]=calcula(sitios.empty() ? primero+12*indice : sitios[i],H);
    }
    static_assert(sizeof(Tres)==3);
    std::ofstream archivo(argv[3],std::ios::binary);
    archivo.write(reinterpret_cast<const char*>(celdas.data()),3*n);
    archivo.close();
    if (!archivo) return 1;
    std::cout << "H, total y observados " << H << " " << total << " " << n << "\n";
    for (int i=0; i<3; ++i) {
        Chico c[32]={};
        for (const auto &t:celdas) ++c[t[i]];
        std::cout << "Corte " << H+(i==2 ? 4 : i);
        for (int j=0;j<32;++j) if (c[j]) std::cout << " " << j << "=" << c[j];
        std::cout << "\n";
    }
}
