// Socios de una clase ternaria de parámetros en un mismo padre.
// Se bifurca en pares e impares desde T^16. Para invertir un impar
// sin información módulo tres se fija la única cifra compatible.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Grande = __uint128_t;

struct Cuenta {
    static constexpr U paso = 589824;
    std::array<U,40> tres{};
    unsigned cifras, maximo, vMax = 0;
    U r = 0;
    std::vector<std::vector<U>> listas;
    std::vector<unsigned char> cubierto;
    explicit Cuenta(unsigned a) : cifras(a), maximo(16), listas(a+1) {
        tres[0] = 1;
        for (unsigned i=1;i<tres.size();++i) tres[i]=3*tres[i-1];
        while ((U(1)<<(maximo-15))<=tres[a+2]) ++maximo;
        cubierto.resize(tres[cifras]);
    }
    void busca(U z, U C, U t, unsigned a, unsigned k, unsigned v) {
        // Para todo l>=0 se tiene m=z+C*l y x=r+paso*(t+3^a*l).
        if (z < r+paso*t && C<=paso*tres[a]) {
            listas[a].push_back(t);
            return;
        }
        unsigned restantes = std::min(maximo-k,vMax-v);
        if (!restantes || (Grande(C)<<restantes)>Grande(tres[restantes])*paso*tres[a]) return;
        if (C%3==0) {
            if (z%3==2) busca((2*z-1)/3,2*C/3,t,a,k+1,v+1);
        } else if (a<cifras) {
            U b=((2-z%3)*(C%3))%3;
            busca((2*(z+b*C)-1)/3,2*C,t+b*tres[a],a+1,k+1,v+1);
        }
        busca(2*z,2*C,t,a,k+1,v);
    }
    void padre(U x) {
        if (x<2 || x>=paso || x%2==0) throw std::invalid_argument("padre");
        r=x;
        unsigned w=0;
        for (int j=0;j<16;++j) {
            w+=x%2;
            x=(x%2 ? 3*x+1 : x)/2;
        }
        if (w<11) throw std::invalid_argument("peso");
        vMax=w+2+cifras;
        for (auto &lista:listas) lista.clear();
        busca(x,tres[w+2],0,0,0,0);
        std::fill(cubierto.begin(),cubierto.end(),0);
        std::cout<<r;
        U suma=0;
        for (unsigned a=0;a<=cifras;++a) {
            suma*=3;
            for (auto t:listas[a]) if (!cubierto[t]) {
                ++suma;
                for (U u=t;u<tres[cifras];u+=tres[a]) cubierto[u]=1;
            }
            std::cout<<','<<suma;
        }
        std::cout<<'\n';
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int cifras=std::stoi(argv[1]);
    if (cifras<0 || cifras>12) throw std::invalid_argument("cifras");
    Cuenta tabla(cifras);
    std::cout<<"padre";
    for (int i=0;i<=cifras;++i) std::cout<<",hasta_"<<i;
    std::cout<<'\n';
    U r;
    while (std::cin>>r) tabla.padre(r);
    return std::cin.eof()?0:1;
}
