// Control independiente. En cada llamada se ensayan todos los bloques de
// preimágenes pares seguidos de una impar, sin imponer un mínimo a la rama.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using U = __uint128_t;
using N = std::uint64_t;
U x, y, maximo[61];
N ramas = 0, nodos = 0;

U natural() {
    std::string texto;
    if (!(std::cin >> texto)) throw std::invalid_argument("faltan datos");
    U a=0;
    for (char c: texto) {
        if (c<'0' || c>'9') throw std::invalid_argument("se esperaba un natural");
        a=10*a+unsigned(c-'0');
        if (a>>84) throw std::invalid_argument("excede 84 bits");
    }
    return a;
}

std::string decimal(U n) {
    if (n<10) return std::to_string(unsigned(n));
    return decimal(n/10)+char('0'+unsigned(n%10));
}

U buscar(U z, int restantes) {
    ++ramas;
    for (int j=restantes; j>=0; --j, z*=2) {
        if (j<=60 && z>maximo[j]) break;
        // Si quedan más de 60 se han gastado menos de 40 pasos. Si quedan
        // hasta 60 se usa la cota explícita. El doble siempre cabe.
        if ((z>>125)!=0) throw std::overflow_error("valor intermedio");
        ++nodos;
        if ((z>=2 && z<=x && (z-2)%9==0) || (z<=y && z>=20 && (z-20)%81==0)) return z;
        if (j && (2*z-1)%3==0) {
            U b=(2*z-1)/3;
            if (b%3) {
                U a=buscar(b,j-1);
                if (a) return a;
            }
        }
    }
    return 0;
}
}

int main() try {
    U k=natural(), plazo=natural();
    if (!k || k>=(U(1)<<77) || plazo>100)
        throw std::invalid_argument("índice o plazo fuera del dominio");
    x=9*k-7;
    y=81*k-61;
    maximo[0]=y;
    for (int j=1;j<=60;++j) maximo[j]=(3*maximo[j-1]+1)/2;
    U n=natural(), contacto=0;
    if (n>1000000) throw std::invalid_argument("demasiadas entradas");
    for (U i=0;i<n;++i) {
        U m=natural(), t=natural();
        if (!m || m>y || t>plazo) throw std::invalid_argument("raíz o plazo inválido");
        if (!contacto && m%3) contacto=buscar(m,int(t));
    }
    std::string resto;
    if (std::cin>>resto) throw std::invalid_argument("datos adicionales");
    std::cout<<ramas<<" "<<nodos<<" "<<decimal(contacto)<<'\n';
    return 0;
} catch (const std::exception& error) {
    std::cerr<<error.what()<<'\n';
    return 1;
}
