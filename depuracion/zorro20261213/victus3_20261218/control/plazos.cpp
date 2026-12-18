// T hasta la primera visita de cualquier origen anterior.
// Todas las trayectorias se cierran en el ciclo conocido o se interrumpe el control.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_set>
#include <vector>

using entero = std::uint64_t;
constexpr entero TOPE = (std::numeric_limits<entero>::max()-2)/3;
constexpr unsigned MODULO = 589824;

entero paso(entero n) {
    assert(n && n<=TOPE);
    return n%2 ? (3*n+1)/2 : n/2;
}

struct Vistos {
    std::vector<entero> bits;
    std::unordered_set<entero> altos;
    explicit Vistos(entero n) : bits((8*n+63)/64) {}
    bool tiene(entero v) const {
        return v/64<bits.size() ? (bits[v/64]>>(v%64))%2 : altos.count(v);
    }
    void anota(entero v) {
        if (v/64<bits.size()) bits[v/64] |= entero(1)<<(v%64);
        else altos.insert(v);
    }
};

#include "atomos.hpp"

struct Cuenta {
    entero n=0, sin_tres=0, sin_centro=0, sin_caida=0, cerca=0;
    void sumar(int h, int tres, int centro, int caida) {
        n++;
        sin_tres += h<tres;
        sin_centro += h<centro;
        sin_caida += h<caida;
        cerca += h<tres && caida<=h+16;
    }
};

struct Padre {
    entero primero=0, maximo_n=0;
    int maximo_j=-1, centro=-1, caida=-1;
    void sumar(entero n, int h, int tres, int j, int d) {
        if (!primero && h<tres) primero=n;
        if (maximo_j<tres) {
            maximo_n=n;
            maximo_j=tres;
            centro=j;
            caida=d;
        }
    }
};

int main(int argc, char **argv) {
    assert(argc==5 || argc==6);
    Atomos atomos;
    const int b=std::stoi(argv[2]);
    assert(b>=20 && b<=30);
    const entero limite=entero(1)<<b;
    std::vector<int> indice(MODULO,-1);
    std::vector<unsigned> restos;
    std::ifstream fuente(argv[1]);
    unsigned r;
    while (fuente>>r) {
        assert(r<MODULO && indice[r]<0 && (restos.empty() || restos.back()<r));
        indice[r]=int(restos.size());
        restos.push_back(r);
        std::string sobran;
        std::getline(fuente,sobran);
    }
    assert(restos.size()==6800 && restos.at(2452)==212383);
    std::vector<Padre> padres(restos.size());
    std::ofstream piloto(argv[3]);
    std::ofstream salida(argv[4]);
    assert(piloto && salida);
    piloto<<"n,h,J3,J,D\n";
    salida<<"a,primero,n_max,J3,J,D\n";
    std::array<std::array<Cuenta,4>,31> cuentas{};
    Vistos vistos(limite);
    vistos.anota(1);
    vistos.anota(2);
    entero pico=2, nuevos=2, todos=0;
    std::vector<entero> ruta;
    int h=0;
    for (entero n=2;n<limite;++n) {
        if ((n&(n-1))==0) h++;
        entero y=n;
        ruta.clear();
        while (!vistos.tiene(y)) {
            assert(ruta.size()<4096);
            ruta.push_back(y);
            y=paso(y);
        }
        const int id=indice[n%MODULO];
        if (id>=0) {
            todos++;
            const int centro=int(ruta.size());
            int tres=std::max(16,centro);
            for (int i=16;i<centro;++i) {
                const entero z=ruta[i];
                assert(z<=TOPE && z%3!=0 && z>2);
                if (vistos.tiene(z/3) && vistos.tiene(3*z+z%3)) {
                    tres=i;
                    break;
                }
            }
            int caida=0;
            entero z=n;
            while (z>=n) {
                assert(caida<4096);
                z=paso(z);
                caida++;
            }
            assert(centro<=caida && tres<=caida);
            if (argc==6) atomos.considera(n,id,tres,centro,caida,ruta,vistos);
            if (restos[id]==212383)
                piloto<<n<<','<<h<<','<<tres<<','<<centro<<','<<caida<<'\n';
            if (h>=16) padres[id].sumar(n,h,tres,centro,caida);
            std::array<int,4> fechas{h-4,h,2*h,3*h};
            for (int j=0;j<4;j++)
                if (fechas[j]>=16)
                    cuentas[h][j].sumar(fechas[j],tres,centro,caida);
        }
        for (entero v:ruta) {
            assert(v>=n && !vistos.tiene(v));
            pico=std::max(pico,v);
            vistos.anota(v);
            nuevos++;
        }
    }
    std::cout<<"log2_inferior,h,total,J3_mayor,J_mayor,D_mayor,cerca16\n";
    for (int i=16;i<b;i++) {
        std::array<int,4> fechas{i-4,i,2*i,3*i};
        for (int j=0;j<4;j++) {
            auto c=cuentas[i][j];
            if (c.n)
                std::cout<<i<<','<<fechas[j]<<','<<c.n<<','<<c.sin_tres<<','
                         <<c.sin_centro<<','<<c.sin_caida<<','<<c.cerca<<'\n';
        }
    }
    int cantidad=0;
    entero ultimo=0;
    for (size_t i=0;i<restos.size();++i) {
        auto p=padres[i];
        cantidad+=p.primero!=0;
        ultimo=std::max(ultimo,p.primero);
        salida<<restos[i]<<','<<p.primero<<','<<p.maximo_n<<','<<p.maximo_j
              <<','<<p.centro<<','<<p.caida<<'\n';
    }
    std::cerr<<"Orígenes 1.."<<limite-1<<" de los padres "<<todos
             <<" sitios distintos "<<nuevos<<" pico T "<<pico<<'\n';
    std::cerr<<"Padres con J3>piso(log2 n) desde 2^16 "<<cantidad
             <<" último primero "<<ultimo<<'\n';
    if (argc==6) atomos.imprime(argv[5]);
    return !(salida && piloto);
}
