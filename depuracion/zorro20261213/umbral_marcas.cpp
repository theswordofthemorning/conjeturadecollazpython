// Primera altura de conexión a uno para cadenas aún abiertas en el corte anterior.
// Invertir las bajadas hasta un prefijo, después T hasta un lado admitido.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using N = std::uint64_t;
using Grande = __uint128_t;
struct Hash {
    std::size_t operator()(Grande n) const {
        return static_cast<N>(n) ^ (static_cast<N>(n>>64)*0x9e3779b97f4a7c15ULL);
    }
};

template<class I>
struct Busqueda {
    I L;
    int H;
    std::vector<I> tope;
    std::unordered_set<I,Hash> vistos;
    explicit Busqueda(int h): L(I(2)<<h), H(6*h/5), tope{81*(L-1)+20} {
        for (int i=0; i<H; ++i) tope.push_back((3*tope.back()+1)/2);
    }
    bool visita(I a, int j) const {
        if (a>tope[j]) return false;
        if ((a%81==20 && a/81<L) || (a%9==2 && a/9<L)) return true;
        if (!j) return false;
        if ((a%9==2 || a%9==8) && visita((2*a-1)/3,j-1)) return true;
        return visita(2*a,j-1);
    }
    bool usado(I a) {
        if (a>tope.back() || !vistos.insert(a).second) return false;
        if (a%3 && visita(a,H)) return true;
        if (a%2 && usado((3*a+1)/2)) return true;
        if (a%3==1 && usado((4*a-1)/3)) return true;
        I v=a+1;
        int signo=3;
        while (!(v%2)) {
            v/=2;
            signo=4-signo;
        }
        if (v%4==static_cast<I>(signo) && usado(2*a+1)) return true;
        return usado(2*a);
    }
};

bool activa(int h, N c) {
    // Para h<=32, 4*(81*2^33+21)*(3/2)^38 < 2^64.
    // Para h<=48 se usan 128 bits. Las llamadas fuera del techo paran al entrar.
    if (h<=32) return Busqueda<N>(h).usado(c);
    if (h<=48) return Busqueda<Grande>(h).usado(c);
    throw std::overflow_error("altura fuera del control");
}

int main(int argc, char **argv) {
    if (argc!=2) throw std::invalid_argument("altura inicial");
    int inicio=std::stoi(argv[1]);
    if (inicio<13 || inicio>21) throw std::invalid_argument("dominio");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    N w, c;
    while (std::cin>>w) {
        std::vector<N> marcas;
        while (std::cin>>c && c) {
            if (c%24!=17) throw std::invalid_argument("marca");
            marcas.push_back(c);
        }
        if (!std::cin || marcas.empty()) throw std::runtime_error("lista");
        std::sort(marcas.rbegin(),marcas.rend());
        int h=inicio;
        N critica=0;
        for (N a:marcas) {
            while (!activa(h,a)) {
                critica=a;
                ++h;
            }
        }
        std::cout<<w<<" "<<h<<" "<<critica<<"\n";
    }
    if (!std::cout || !std::cin.eof()) throw std::runtime_error("tabla");
}
