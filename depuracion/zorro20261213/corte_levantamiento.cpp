// Dos recorridos, uno a cada lado de un umbral. Entrada igual a
// bandas_levantamiento.cpp. El parámetro es el exponente del umbral.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = __uint128_t;
using N = std::uint64_t;
N k, mayor;
int plazo;
U corte, limite[61], minimo[61];
std::vector<U> objetivo;
N bajos=0, raices=0, llamadas=0, clases=0, altos=0, ramas=0;

bool permite(U z) {
    U a=z+1;
    bool invierte=false;
    while (!(a&1)) {
        a>>=1;
        invierte=!invierte;
    }
    return ((a&3)==3)!=invierte;
}

bool anterior(U b,int j) {
    ++llamadas;
    if (b>limite[j]) return false;
    if (b<=mayor && (b%81==20 || (b%9==2 && b<9*k+2))) return true;
    if (j==plazo) return false;
    if (b%3==2 && (2*b-1)%9!=0 && anterior((2*b-1)/3,j+1)) return true;
    return anterior(b*2,j+1);
}

// Cinco colas ordenadas, una de iniciales y una por cada clase de bajada.
bool inferiores() {
    std::deque<U> colas[5];
    for (U b:objetivo) {
        colas[0].push_back(b);
        if (b%3==2) colas[0].push_back((2*b-1)/3);
        if (b%2 && permite(b/2)) colas[0].push_back(b/2);
    }
    std::sort(colas[0].begin(),colas[0].end());
    for (;;) {
        U a=corte+1;
        for (auto& r:colas)
            if (!r.empty() && r.front()<a) a=r.front();
        if (a>corte) return false;
        for (auto& r:colas)
            while (!r.empty() && r.front()==a) r.pop_front();
        ++bajos;
        if (a%3) {
            ++raices;
            if (anterior(a,0)) return true;
        }
        if (a*2<=corte) colas[1].push_back(2*a);
        if (a>1 && a%3==1 && (4*a-1)/3<=corte) colas[2].push_back((4*a-1)/3);
        if (a%2 && (3*a+1)/2<=corte) colas[3].push_back((3*a+1)/2);
        if (permite(a) && a*2+1<=corte) colas[4].push_back(2*a+1);
    }
}

bool toca(U b) {
    return b<=objetivo.back() && b>=objetivo.front() &&
        std::binary_search(objetivo.begin(),objetivo.end(),b);
}

bool bajar(U z) {
    if (2*z+1<objetivo.front()) return false;
    ++ramas;
    if (toca(z) || ((z%2) && toca((3*z+1)/2))) return true;
    const bool sube=permite(z);
    if (sube && toca(2*z+1)) return true;
    if (z==1) return false;
    if ((z%2==0 || !sube) && bajar(z/2)) return true;
    if (z%4==1 && bajar((3*z+1)/4)) return true;
    return z%3==2 && bajar((2*z-1)/3);
}

// En el lado inicial correspondiente a r+2^j*t se obtiene z+a*t a fecha j.
bool superiores(N r,U z,U a,int j) {
    if (r>=k) return false;
    const N n=(k-1-r)>>j;
    if (z+n*a<minimo[j]) return false;
    ++clases;
    for (N t=n;z+t*a>corte;--t) {
        ++altos;
        if (bajar(z+t*a)) return true;
        if (!t) break;
    }
    if (j==plazo) return false;
    N otro=r+(N(1)<<j);
    if (z%2) return superiores(r,(3*z+1)/2,3*a,j+1) ||
                     superiores(otro,(z+a)/2,a,j+1);
    return superiores(r,z/2,a,j+1) || superiores(otro,(3*(z+a)+1)/2,3*a,j+1);
}

int exponente(const std::string& texto) {
    int m;
    const auto fin=texto.data()+texto.size();
    auto r=std::from_chars(texto.data(),fin,m);
    if (r.ec!=std::errc{} || r.ptr!=fin || m<0 || m>30)
        throw std::invalid_argument("exponente fuera de rango");
    return m;
}

U valor() {
    std::string t;
    if (!(std::cin>>t)) throw std::invalid_argument("dato ausente");
    U a=0;
    for (char c:t) {
        if (c<'0' || c>'9') throw std::invalid_argument("dato inválido");
        a=a*10+unsigned(c-'0');
        if (a>>100) throw std::invalid_argument("dato demasiado grande");
    }
    if (!a) throw std::invalid_argument("dato nulo");
    return a;
}
}

int main(int argc,char** argv) try {
    if (argc!=2) throw std::invalid_argument("uso: corte_levantamiento exponente");
    const int m=exponente(argv[1]);
    int n;
    if (!(std::cin>>k>>plazo>>n) || !k || k>(N(1)<<51) ||
        plazo<0 || plazo>60 || n<=0 || n>100000)
        throw std::invalid_argument("parámetros");
    for (int i=0;i<n;++i) objetivo.push_back(valor());
    std::string sobra;
    if (std::cin>>sobra) throw std::invalid_argument("datos adicionales");
    std::sort(objetivo.begin(),objetivo.end());
    mayor=81*k+19;
    limite[plazo]=mayor;
    corte=U(mayor)<<m;
    minimo[plazo]=corte+1;
    for (int j=plazo-1;j>=0;j--) {
        limite[j]=(3*limite[j+1]+1)/2;
        minimo[j]=(2*minimo[j+1]+1)/3;
    }
    bool contacto=inferiores() || superiores(0,2,9,0) || superiores(0,20,81,0);
    std::cout<<bajos<<" "<<raices<<" "<<llamadas<<" "
             <<clases<<" "<<altos<<" "<<ramas<<" "<<contacto<<'\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
