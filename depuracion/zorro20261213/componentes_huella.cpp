// Primer índice hasta el que hay que permitir intermediarios.
// Se usan las hojas y el filtro demostrado en FechasTerminales.lean.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Entero = std::uint64_t;
using Byte = std::uint8_t;

Entero t(Entero a) {
    return a%2 ? (3*a+1)/2 : a/2;
}

bool posible(Entero a) {
    while (a%16 == 3) a = 6*(a/16)+1;
    return a%16 == 11 || a%32 == 23;
}

bool inferior(Entero a) {
    int r = __builtin_ctzll(a+1);
    return (((a+1) >> r) & 3) == (r%2 ? 3 : 1);
}

struct Hojas {
    std::vector<std::pair<Entero, Byte>> lista;
    void bajar(Entero a, Byte i) {
        bool hecho = false;
        if (a > 1 && (a%2 == 0 || inferior(a))) {
            hecho = true;
            bajar(a/2, i);
        }
        if (a > 1 && a%4 == 1) {
            hecho = true;
            bajar((3*a+1)/4, i);
        }
        if (a%3 == 2) {
            hecho = true;
            bajar((2*a-1)/3, i);
        }
        if (!hecho) {
            for (auto [b, j] : lista) if (a == b) return;
            lista.emplace_back(a, i);
        }
    }
    void cargar(Entero a, int J, bool filtrar) {
        lista.clear();
        bajar(a, 0);
        for (int i = 1; i <= J; ++i) {
            bool abrir = !filtrar || posible(a);
            a = t(a);
            if (abrir) {
                bajar(a, static_cast<Byte>(i));
            }
        }
    }
};

// En los dos bits inferiores se codifican los lados del primer índice.
struct Primeros {
    std::vector<int> tabla;
    std::unordered_map<Entero,int> resto;
    explicit Primeros(int h) : tabla(Entero(1) << (h+7)) {}
    int &dato(Entero a) {
        if (a < tabla.size()) return tabla[a];
        return resto[a];
    }
};

struct Componentes {
    std::vector<int> padre, salida;
    std::vector<bool> gemelos;
    explicit Componentes(int L) : padre(2*L), salida(2*L,L), gemelos(L) {
        std::iota(padre.begin(),padre.end(),0);
    }
    int raiz(int i) {
        while (i!=padre[i]) {
            padre[i]=padre[padre[i]];
            i=padre[i];
        }
        return i;
    }
    void unir(int a, int b, int l) {
        a=raiz(a);
        b=raiz(b);
        if (a==b) return;
        if (a>b) std::swap(a,b);
        padre[b]=a;
        if (a/2==b/2) gemelos[a/2]=true;
        else {
            salida[b]=l;
            if (gemelos[b/2]) salida[b+1]=l;
        }
    }
};

int main(int argc, char **argv) {
    if (argc!=4) throw std::invalid_argument("h H filtrar");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    bool filtrar=std::stoi(argv[3])!=0;
    // Para h<=21 y H<=40, cada a+1 queda por debajo de 2^56.
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    int N=1<<h, L=2*N;
    Primeros registro(h);
    Componentes c(L);
    std::vector<int> dos(2*L,L);
    Hojas lado;
    for (int l=0; l<L; ++l) {
        for (int b=0; b<2; ++b) {
            int i=2*l+b, minimo=l;
            lado.cargar(b ? 81ULL*l+20 : 9ULL*l+2,H,filtrar);
            for (auto fila:lado.lista) {
                int &p=registro.dato(fila.first);
                if (!p) p=4*l+(1<<b);
                else {
                    int m=p/4;
                    minimo=std::min(minimo,m);
                    c.unir(i,2*m+int((p&1)==0),l);
                    if (m==l) p|=1<<b;
                }
            }
            if (minimo==l) continue;
            dos[i]=l;
            for (auto fila:lado.lista) {
                int p=registro.dato(fila.first), m=p/4;
                if (m<=minimo) continue;
                for (int u=0; u<2; ++u) {
                    if (p&(1<<u)) dos[2*m+u]=std::min(dos[2*m+u],l);
                }
            }
        }
        // Si y acaba de entrar y toca a x, puede usar el vecino previo de x.
        if (c.salida[2*l+1]==l) dos[2*l+1]=l;
    }
    for (int k=N; k<L; ++k) {
        int x=c.salida[2*k], y=c.salida[2*k+1];
        if (x==k && y==k) continue;
        int u=dos[2*k], v=dos[2*k+1];
        if (u<x || v<y || (x==k)!=(u==k) || (y==k)!=(v==k))
            throw std::logic_error("orden de los alcances");
        std::cout<<k<<" "<<x<<" "<<y<<" "<<u<<" "<<v<<"\n";
    }
}
