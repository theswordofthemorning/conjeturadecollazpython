// Verificación escalar independiente de los 3^17 pesos de NewTree.
// Se leen enteros de 16 bits antes de toda operación en paralelo de Lean.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using entero = std::uint64_t;
using lista = std::vector<std::uint32_t>;

constexpr entero fila = 6561, paso = 1641, total = fila*fila;
constexpr entero tope = (1ull<<27)-1, base = 1ull<<28;
constexpr entero eje = 76917044, larga = 207107160, corta = 386904479;

int digito(char c) {
    if ('0'<=c && c<='9') return c-'0';
    assert('a'<=c && c<='f');
    return 10+c-'a';
}

void leer(const std::string &dir, lista &u) {
    entero numero = 0;
    for (char c='A'; c<='I'; ++c) {
        std::ifstream f(dir+"/TreeNewData"+c+".lean");
        assert(f);
        std::string s;
        while (std::getline(f,s)) {
            if (s.find("def field")!=0) continue;
            entero i = std::stoul(s.substr(9));
            assert(i<fila && i%3!=1 && i==numero/2*3+numero%2*2);
            ++numero;
            std::string campos;
            for (int l=0; l<16; ++l) {
                f>>s;
                assert(f && s.size()==1643 && s.substr(0,2)=="0x");
                campos+=s.substr(2);
            }
            for (entero j=0; j<fila; ++j) {
                const entero k = 4*(j%paso)+j/paso;
                entero dato = 0;
                for (int l=0; l<4; ++l)
                    dato = 16*dato+digito(campos[campos.size()-4*(k+1)+l]);
                u[i+fila*j] = ((8192+(dato%8192))<<(6+dato/8192))&tope;
            }
        }
    }
    assert(numero*3==2*fila);
    for (entero i=1; i<total; i+=3) u[i]=eje*u[(4*i+2)%total]/base;
    assert(tope<=61*u[1]);
}

entero avanzar(entero p, entero otros) {
    return std::min({tope*base,p+otros,220*p})/base;
}

void levantar(const lista &u, lista &v) {
    // La recurrencia se recorre hacia atrás por los cuatro destinos
    // deterministas. Sólo se necesita guardar cinco índices por rama.
    for (entero i=0; i<total; ++i) {
        for (int lado=0; lado<2; ++lado) {
            entero h[5] = {i};
            for (int l=0; l<4; ++l) {
                bool corto = (lado+l)%2;
                h[l+1] = (corto ? 16*h[l]+14 : 4*h[l])%total;
            }
            entero x = u[(3*i+2*lado)%total], pico = x;
            for (int l=1; l<=4; ++l) {
                entero y = u[(3*h[l]+2*((lado+l)%2))%total];
                for (int j=l-1; j>=0; --j) {
                    if ((lado+j)%2) y = avanzar(eje*(eje*y/base),corta*u[(2*h[j]+1)%total]);
                    else y = avanzar(eje*y,larga*u[(4*h[j])%total]);
                }
                if (l<4) pico = std::max(pico,y);
                else assert(x<=y);
            }
            v[3*i+2*lado] = pico;
        }
    }
    for (entero i=0; i<total; ++i) v[3*i+1]=eje*v[3*((4*i+2)%total)]/base;
}

void verificar(const lista &u, const lista &v) {
    entero num = 1, den = 1, arg = 0;
    entero minimo = tope, maximo = 0;
    auto peso = [&](entero i) -> entero { return v[i%v.size()]; };
    for (entero i=0; i<v.size(); ++i) {
        const entero x = v[i], h = i/3;
        assert(x>=u[i%total] && x>0 && x<=tope && x<=61*v[1]);
        minimo = std::min(minimo,x);
        maximo = std::max(maximo,x);
        const entero a = eje*peso(4*i+2);
        const entero b = i%3==0 ? larga*peso(4*h) : (i%3==1 ? 0 : corta*peso(2*h+1));
        assert(base*x<=a+b && base*x<=220*a);
        if ((__uint128_t)den*a<(__uint128_t)num*base*x) {
            num = a;
            den = base*x;
            arg = i;
        }
    }
    std::cout<<"periodo="<<v.size()<<" filas="<<total<<" en_5="<<v[1]
             <<" minimo="<<minimo<<" maximo="<<maximo
             <<" cuota_minima="<<num<<"/"<<den<<" indice="<<arg<<"\n";
}

int main(int argc, char **argv) {
    if (argc!=2 && argc!=3) {
        std::cerr<<"Uso: pesos directorio_Level_Count_Data [salida_binaria]\n";
        return 1;
    }
    lista u(total), v(3*total);
    leer(argv[1],u);
    levantar(u,v);
    verificar(u,v);
    if (argc==3) {
        std::ofstream f(argv[2],std::ios::binary);
        f.write(reinterpret_cast<const char *>(v.data()), v.size()*sizeof(v[0]));
        f.close();
        assert(f);
    }
}
