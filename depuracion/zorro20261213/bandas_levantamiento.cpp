// Enumeración inversa completa hasta el máximo certificado por cada prefijo.
// Entrada: k, H, tamaño de la unión, valores (en decimal, separados por espacios).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Entero = __uint128_t;
using Indice = std::uint64_t;
constexpr Entero tope = Entero(1)<<100;

Entero leer() {
    std::string s;
    if (!(std::cin>>s)) throw std::invalid_argument("falta un entero");
    Entero z=0;
    for (char c:s) {
        if (c<'0' || c>'9') throw std::invalid_argument("entrada no decimal");
        z=10*z+unsigned(c-'0');
        if (z>=tope) throw std::invalid_argument("entero demasiado grande");
    }
    return z;
}

std::string decimal(Entero z) {
    if (z<10) return std::to_string(unsigned(z));
    return decimal(z/10)+char('0'+(z%10));
}

bool superior(Entero n) {
    ++n;
    unsigned potencia=1;
    while (n%2==0) {
        n/=2;
        potencia=4-potencia;
    }
    return (potencia*(n%4))%4==3;
}

// El paso es la diferencia entre dos imágenes consecutivas de una misma clase.
// num es la cantidad de índices, sup es la mayor imagen del grupo.
struct Maximo {
    int plazo;
    Entero valor=0;
    Indice grupos=0;
    void avanzar(Indice num, Entero sup, Entero paso, int faltan) {
        if (!num) return;
        ++grupos;
        valor=std::max(valor,sup);
        if (!faltan) return;
        Entero cota=sup;
        for (int j=0;j<faltan;j++) cota=(3*cota+1)/2;
        if (cota<=valor) return;
        const bool impar=sup%2;
        if (impar) avanzar((num+1)/2,(3*sup+1)/2,3*paso,faltan-1);
        else if (num>1) avanzar(num/2,(3*(sup-paso)+1)/2,3*paso,faltan-1);
        if (!impar) avanzar((num+1)/2,sup/2,paso,faltan-1);
        else if (num>1) avanzar(num/2,(sup-paso)/2,paso,faltan-1);
    }
    void calcular(Indice k) {
        avanzar(k,81*k-61,81,plazo);
        avanzar(k,9*k-7,9,plazo);
    }
};

// En [2^n,2^(n+1)) se usan cuatro subintervalos iguales.
unsigned banda(Entero a) {
    unsigned n=0;
    for (Entero b=a; b>=4; b>>=1) ++n;
    if (!n) return unsigned(a);
    return 4*(n+1)+unsigned(a>>(n-1))-4;
}

struct Inversa {
    Entero x, y, maximo;
    int plazo;
    std::vector<Entero> cotas;
    std::vector<Entero> pendientes[410];
    Indice valores=0, posibles=0, pruebas=0;
    int actual=-1;
    Inversa(Indice k,int H,Entero m) : x(9*k-7), y(81*k-61), maximo(m), plazo(H) {
        cotas.push_back(y);
        for (int j=1;j<=H;j++) cotas.push_back((3*cotas.back()+1)/2);
    }
    void poner(Entero b) {
        if (b>maximo) return;
        int i=int(banda(b));
        if (i<=actual || i>=410) throw std::logic_error("orden de las bandas");
        pendientes[i].push_back(b);
    }
    void inicio(Entero b) {
        poner(b);
        if ((2*b-1)%3==0) poner((2*b-1)/3);
        if (b%2 && b>1 && superior((b-1)/2)) poner((b-1)/2);
    }
    bool visita(Entero a,int quedan) {
        while (quedan>=0 && a<=cotas[quedan]) {
            ++pruebas;
            if (a<=y && (a%81==20 || (a<=x && a%9==2))) return true;
            if (quedan && (a%9==2 || a%9==8) && visita((2*a-1)/3,quedan-1))
                return true;
            --quedan;
            a*=2;
        }
        return false;
    }
    bool ejecutar() {
        for (actual=0; actual<410; ++actual) {
            auto& v=pendientes[actual];
            std::sort(v.begin(),v.end());
            v.erase(std::unique(v.begin(),v.end()),v.end());
            for (Entero a:v) {
                ++valores;
                if (a%3!=0) {
                    ++posibles;
                    if (visita(a,plazo)) return true;
                }
                poner(2*a);
                if (a>1 && a%3==1) poner((4*a-1)/3);
                if (a%2) poner((3*a+1)/2);
                if (superior(a)) poner(2*a+1);
            }
            std::vector<Entero>().swap(v);
        }
        return false;
    }
};
}

int main() try {
    Entero k=leer(), h=leer(), n=leer();
    if (!k || k>(Entero(1)<<51) || h>60 || !n || n>100000)
        throw std::invalid_argument("parámetros");
    Maximo m{int(h)};
    m.calcular(Indice(k));
    Inversa inv(Indice(k),int(h),m.valor);
    for (Entero i=0;i<n;i++) {
        Entero a=leer();
        if (!a) throw std::invalid_argument("valor nulo");
        inv.inicio(a);
    }
    std::string resto;
    if (std::cin>>resto) throw std::invalid_argument("fin de datos");
    bool apoyo=inv.ejecutar();
    std::cout<<decimal(m.valor)<<" "<<m.grupos<<" "<<inv.valores<<" "
             <<inv.posibles<<" "<<inv.pruebas<<" "<<apoyo<<'\n';
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
