// Segundo control. Para cada blanco consultado se toma el menor origen
// que lo toca antes de su primera caída. No se conserva la unión de órbitas.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using N = std::uint64_t;
using Fila = std::vector<N>;

std::vector<Fila> filas(const char *nombre) {
    std::ifstream archivo(nombre);
    std::string linea;
    assert(std::getline(archivo,linea));
    std::vector<Fila> salida;
    while (std::getline(archivo,linea)) {
        std::replace(linea.begin(),linea.end(),',',' ');
        std::istringstream partes(linea);
        Fila fila;
        N v;
        while (partes>>v) fila.push_back(v);
        salida.push_back(fila);
    }
    return salida;
}

N siguiente(N n) {
    assert(n>0 && n<(std::numeric_limits<N>::max()-2)/3);
    if (n&1) n+=n+n+1;
    return n>>1;
}

unsigned altura(N n) {return 63-__builtin_clzll(n);}
std::unordered_map<N,N> menor;
std::array<bool,1u<<22> filtro;
void pide(N x) {
    menor.emplace(x,0);
    filtro[x%filtro.size()]=true;
}
void trio(N x) {
    assert(x>2 && x%3!=0);
    pide(x);
    pide((x-x%3)/3);
    pide(3*x+x%3);
}
N blanco(N n, N h) {
    while (h--) n=siguiente(n);
    return n;
}
bool hay(N y, N n) {
    auto m=menor.at(y);
    return m>0 && m<n;
}
bool cumple(N n, N h) {
    N z=blanco(n,h);
    return hay(z,n) || (hay((z-z%3)/3,n) && hay(3*z+z%3,n));
}
void revisa(N n,N t,N j,N d,bool pedir) {
    assert(t>=16 && t<=d && j<=d);
    if (pedir) {
        trio(blanco(n,t));
        if (t>16) trio(blanco(n,t-1));
        pide(blanco(n,j));
        if (j) pide(blanco(n,j-1));
        return;
    }
    assert(cumple(n,t) && (t==16 || !cumple(n,t-1)));
    assert(hay(blanco(n,j),n) && (!j || !hay(blanco(n,j-1),n)));
    N v=n;
    for (N h=0;h<d;h++) {
        assert(v>=n);
        v=siguiente(v);
    }
    assert(v<n);
}

int main(int argc,char **argv) {
    assert(argc==3);
    auto padres=filas(argv[1]), piloto=filas(argv[2]);
    assert(padres.size()==6800 && padres[2452][0]==212383);
    N cota=0, pruebas=0;
    std::array<N,3> pasan{};
    N peor=10000;
    for (bool pedir:{true,false}) {
        for (const auto &f:padres) {
            assert(f.size()==6 && f[1]>=65536 && f[1]%589824==f[0]);
            assert(f[2]>=65536 && f[2]%589824==f[0]);
            cota=std::max({cota,f[1],f[2]});
            for (N n=f[0];n<=f[1];n+=589824) if (n>=65536) {
                if (pedir) trio(blanco(n,altura(n)));
                else {
                    pruebas++;
                    assert(cumple(n,altura(n))==(n<f[1]));
                }
            }
            revisa(f[2],f[3],f[4],f[5],pedir);
            if (!pedir) {
                peor=std::min(peor,f[3]);
                for (int i=0;i<3;i++) pasan[i]+=f[3]>(i+1)*altura(f[2]);
            }
        }
        N indice=0;
        for (const auto &f:piloto) {
            assert(f.size()==5 && f[0]==212383+589824*indice && f[1]==altura(f[0]));
            cota=std::max(cota,f[0]);
            revisa(f[0],f[2],f[3],f[4],pedir);
            ++indice;
        }
        if (!pedir) break;
        for (N m=1;m<cota;m++) {
            N n=m;
            unsigned largo=0;
            do {
                if (filtro[n%filtro.size()]) {
                    auto it=menor.find(n);
                    if (it!=menor.end() && it->second==0) it->second=m;
                }
                n=siguiente(n);
                largo++;
                assert(largo<4096);
            } while (m==1 ? n!=1 : n>=m);
        }
    }
    std::cout<<"Menores hasta "<<cota-1<<" blancos consultados "<<menor.size()<<'\n';
    std::cout<<"Pruebas de la primera demora "<<pruebas<<" padres "<<padres.size()
             <<" filas del piloto "<<piloto.size()<<'\n';
    std::cout<<"Menor J3 entre los testigos elegidos "<<peor<<'\n';
    std::cout<<"Testigos elegidos con J3 superior a 1, 2 o 3 veces piso(log2 n)";
    for (auto cantidad:pasan) std::cout<<' '<<cantidad;
    std::cout<<'\n';
}
