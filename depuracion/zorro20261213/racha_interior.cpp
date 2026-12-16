// Dos controles independientes a 24 pasos. Invertir sólo las entradas
// impares desde cada llegada y recorrer las parejas por índice creciente.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Valor = std::uint64_t;
constexpr unsigned H = 24;
using Camino = std::array<Valor,H+1>;
using Cuenta = std::array<Valor,H+2>;

Camino prefijo(Valor a) {
    // Para h<=21 se parte de a+1<2^29 y cada paso añade a lo sumo un bit.
    Camino p;
    for (auto& z : p) {
        z=a;
        a=a%2 ? (3*a+1)/2 : a/2;
    }
    return p;
}

struct Sitios {
    std::vector<bool> bajos;
    std::unordered_set<Valor> altos;

    explicit Sitios(Valor n) : bajos(256*n) {}
    bool contiene(Valor z) const {
        return z<bajos.size() ? bajos[z] : altos.count(z)>0;
    }
    void agregar(const Camino& camino) {
        for (Valor z : camino) {
            if (z<bajos.size()) bajos[z]=true;
            else altos.insert(z);
        }
    }
};

struct Control {
    Valor n;
    Cuenta citas{}, iniciales{}, nuevas{}, primeras{}, posibles{}, reducidas{};
    std::vector<bool> inicial;
    std::vector<bool> interior;
    explicit Control(Valor inicio) : n(inicio), inicial(n), interior(n) {}

    void invertir(Valor l, bool izquierdo, const Camino& p) {
        for (unsigned j=0; j<=H; ++j) {
            Valor z=p[j];
            // Si T^i(y) tiene i entradas impares, todos sus antecesores
            // de esa racha se reconstruyen con la inversa impar.
            for (unsigned i=0; i<=H && z>=81*n+20; ++i) {
                if (z%81==20) {
                    Valor k=(z-20)/81;
                    if (k<2*n && (l<k || (l==k && izquierdo))) {
                        if (i>=j) throw std::logic_error("orden de las fechas");
                        ++citas[i];
                        if (i==0) {
                            inicial[k-n]=true;
                            ++iniciales[j];
                        }
                        if (p[j-i]!=z) {
                            interior[k-n]=true;
                            ++nuevas[i];
                            if (p[j-1]!=2*p[j] && i==1)
                                throw std::logic_error("predecesor de la entrada");
                            if (k!=3835215 || p[0]!=272418815 || j-i!=22)
                                throw std::logic_error("familia de borde");
                        }
                    }
                }
                if (z%3!=2) break;
                z=(2*z-1)/3;
            }
        }
    }

    void revisar(Valor k, const Camino& y, const Sitios& union_previa, std::ofstream& salida) {
        unsigned s=0, primero=H+1;
        while (s<H && y[s]%2) ++s;
        for (unsigned i=0; i<=H; ++i) {
            bool elegible=y[i]%3==2;
            bool temprana=i==1 && k%2==1 &&
                (k%4782969==3835215 || k%14348907==12692565);
            bool reducida=elegible && (i==0 || i>=s+2 || temprana);
            posibles[i]+=elegible;
            reducidas[i]+=reducida;
            if (primero>H && union_previa.contiene(y[i])) {
                if (!reducida) throw std::logic_error("primera fecha descartada");
                primero=i;
            }
        }
        if (inicial[k-n]!=(primero==0) ||
            (inicial[k-n] || interior[k-n])!=(primero<=s))
            throw std::logic_error("los dos recorridos discrepan");
        ++primeras[primero];
        if (primero>H || interior[k-n]) salida<<k<<" "<<s<<" "<<primero<<"\n";
    }

    void resumen(unsigned h) const {
        std::cout<<"franja "<<h<<" plazo "<<H<<"\n";
        std::cout<<"fecha citas_racha j_inicial desfase_nuevo primera_global mod3 tras_filtro\n";
        for (unsigned i=0; i<=H+1; ++i)
            std::cout<<i<<" "<<citas[i]<<" "<<iniciales[i]<<" "<<nuevas[i]<<" "
                     <<primeras[i]<<" "<<posibles[i]<<" "<<reducidas[i]<<"\n";
    }
};

int main(int argc, char** argv) {
    if (argc!=3) throw std::invalid_argument("altura salida");
    int h=std::stoi(argv[1]);
    if (h!=20 && h!=21) throw std::invalid_argument("altura 20 o 21");
    Valor n=1u<<h;
    Control control(n);
    Sitios sitios(n);
    std::ofstream salida(argv[2]);
    salida.exceptions(std::ios::badbit|std::ios::failbit);
    for (Valor l=0; l<2*n; ++l) {
        Camino x=prefijo(9*l+2), y=prefijo(81*l+20);
        control.invertir(l,true,x);
        control.invertir(l,false,y);
        sitios.agregar(x);
        if (l>=n) control.revisar(l,y,sitios,salida);
        sitios.agregar(y);
    }
    control.resumen(h);
}
