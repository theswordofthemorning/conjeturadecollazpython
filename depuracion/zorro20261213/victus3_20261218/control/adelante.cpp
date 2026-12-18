// Segundo conteo, en la dirección del tiempo. Cada columna es el peso
// y cada fila un resto. Se prueban palabras inversas de ambas paridades.
// g++ -std=c++17 -O3 adelante.cpp -lgmpxx -lgmp -o adelante
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Natural = std::uint64_t;
using Fila = std::vector<mpz_class>;
using Tabla = std::vector<Fila>;

struct Precio {
    Natural numerador=1, denominador=1;
    void recorrer(Natural x, unsigned d, Natural tres=1, Natural dos=1) {
        if (tres*denominador > dos*numerador) {
            numerador = tres;
            denominador = dos;
        }
        if (!d) return;
        Natural limite=tres;
        for (unsigned i=0; i<d; ++i) limite *= 3;
        if (2*dos >= limite) return;
        recorrer(2*x,d,tres,2*dos);
        if (x%3==2) recorrer((2*x-1)/3,d-1,3*tres,2*dos);
    }
};

struct Modelo {
    unsigned m=3, h, d;
    std::vector<Precio> precios;
    std::vector<std::vector<unsigned>> umbral, previos;
    std::vector<unsigned> minimos;
    std::vector<unsigned> pares, impares;
    Modelo(unsigned reloj, unsigned presupuesto) : h(reloj), d(presupuesto) {
        if (h<30 || h>8192 || d>7) throw std::invalid_argument("Parámetros fuera de rango");
        for (unsigned i=1; i<d; ++i) m*=3;
        precios.resize(m);
        pares.resize(m);
        impares.resize(m);
        previos.resize(m);
        umbral.resize(m);
        minimos.resize(h+1);
        for (unsigned c=1; c<m; ++c) if (c%3) {
            precios[c].recorrer(c,d);
            pares[c]=(c+(c%2)*m)/2;
            impares[c]=((3*c+1+((3*c+1)%2)*m)/2)%m;
            previos[impares[c]].push_back(c);
            assert(pares[c]%3 && impares[c]%3);
            umbral[c].resize(h+1);
            mpz_class a=precios[c].denominador, b=precios[c].numerador;
            unsigned peso=0;
            for (unsigned j=0; j<=h; ++j) {
                while (a<b) {
                    a*=3;
                    ++peso;
                }
                umbral[c][j]=peso;
                b*=2;
            }
        }
        unsigned w=0;
        mpz_class a=1;
        for (unsigned j=0; j<=h; ++j) {
            if (mpz_sizeinbase(a.get_mpz_t(),2)<=j) {
                a*=3;
                ++w;
            }
            minimos[j]=w;
        }
    }

    mpz_class contar(const std::string &perfil, bool cruza) const {
        // Reserva sólo la banda entre el peso mínimo y el máximo.
        const unsigned ancho=h-minimos[h]+2;
        Tabla viva(m), nueva(m);
        for (unsigned i=1; i<m; ++i) if (i%3) {
            viva[i].resize(ancho);
            nueva[i].resize(ancho);
        }
        using Condicion=std::array<unsigned,3>;
        std::map<Condicion,Natural> abiertas;
        for (unsigned a=0; a<(1u<<14); ++a) {
            char signo=cruza ? perfil[a] : '-';
            if (signo=='.' || signo=='=') continue;
            Natural x=212383+589824*Natural(a);
            unsigned w=0;
            for (unsigned j=0; j<=30; ++j) {
                if (j>=16 && umbral[x%m][j]>w) break;
                if (j==30) {
                    if (signo=='-') ++viva[x%m][w-minimos[30]];
                    else abiertas[{unsigned(x%m),w,unsigned(signo=='<')}]++;
                } else {
                    w+=x%2;
                    x=x%2 ? (3*x+1)/2 : x/2;
                }
            }
        }
        for (unsigned j=31; j<=h; ++j) {
            const unsigned antes=minimos[j-1];
            const unsigned ahora=minimos[j];
            const unsigned ancho_anterior=j-antes;
            for (unsigned c=1; c<m; ++c) if (c%3) {
                const auto& par=viva[(2*c)%m];
                auto& fila=nueva[c];
                unsigned i=0;
                for (unsigned w=ahora; w<=j; ++w,++i) {
                    if (w<umbral[c][j] || w-antes>=ancho_anterior)
                        fila[i]=0;
                    else
                        fila[i]=par[w-antes];
                }
                for (unsigned z:previos[c]) {
                    const auto& impar=viva[z];
                    for (unsigned w=std::max(antes+1,umbral[c][j]); w<=j; ++w)
                        fila[w-ahora]+=impar[w-1-antes];
                }
            }
            std::map<Condicion,Natural> siguen;
            for (auto const& [k,n] : abiertas) {
                auto [c,w,b]=k;
                for (unsigned e=0; e<2; ++e) {
                    const unsigned z=e?impares[c]:pares[c];
                    if (w+e<umbral[z][j]) continue;
                    if (c%3==2) siguen[{z,w+e,b}]+=n;
                    else if (e==b) nueva[z][w+e-ahora]+=n;
                }
            }
            viva.swap(nueva);
            abiertas.swap(siguen);
        }
        mpz_class total=0;
        for (unsigned c=1; c<m; ++c) if (c%3)
            for (unsigned w=minimos[h];w<=h;++w) total+=viva[c][w-minimos[h]];
        total*=2;
        for (auto const& [k,n] : abiertas) total+=n;
        return total;
    }
};

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    std::string perfil;
    std::ifstream archivo(argv[1]);
    if (!(archivo>>perfil) || perfil.size()!=16384) return 2;
    unsigned h=std::stoul(argv[2]), d=std::stoul(argv[3]);
    Modelo m(h,d);
    for (bool cruza : {false,true}) {
        mpz_class num=m.contar(perfil,cruza);
        mpz_class den=mpz_class(1)<<(h-15);
        if (cruza) {
            num*=3791597;
            den*=4782969;
        }
        mpq_class resultado(num,den);
        resultado.canonicalize();
        std::cout << h << " " << d << " " << cruza << " "
                  << resultado.get_num().get_str() << " "
                  << resultado.get_den().get_str() << std::endl;
    }
}
