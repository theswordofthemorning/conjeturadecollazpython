// Control independiente. Buscar por capas las rutas de bajadas al revés.
// Para cada sitio, retroceder T en una pila con el tope real redondeado hacia arriba.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Natural = __uint128_t;
using Corto = std::uint64_t;
struct Huella {
    std::size_t operator()(Natural z) const {
        return std::hash<Corto>{}(Corto(z) + 17*Corto(z>>64));
    }
};

struct Corte {
    Natural limite, techo[62];
    int H;
    std::unordered_set<Natural,Huella> usados;
    std::vector<Natural> capa, nueva;
    explicit Corte(int h): limite(Natural(1)<<(h+1)), H(h+h/5) {
        techo[0]=81*limite;
        for (int i=1; i<=H; ++i) techo[i]=techo[i-1]+(techo[i-1]+1)/2;
    }
    bool lado(Natural z) const {
        struct Punto { Natural x; int k; };
        Punto pila[64];
        int n=1;
        pila[0]={z,H};
        while (n) {
            auto [x,k]=pila[--n];
            if (x>techo[k] || !(x%3)) continue;
            if (x%9==2) {
                Natural l=(x-2)/9;
                if (l<limite || (l%9==2 && (l-2)/9<limite)) return true;
            }
            if (k) {
                pila[n++]={x+x,k-1};
                if (x%3==2) pila[n++]={(x+x-1)/3,k-1};
            }
        }
        return false;
    }
    bool toca(Natural c) {
        capa.clear();
        usados.clear();
        capa.push_back(c);
        while (!capa.empty()) {
            nueva.clear();
            for (Natural z:capa) {
                if (z>techo[H] || !usados.insert(z).second) continue;
                if (lado(z)) return true;
                nueva.push_back(z+z);
                Natural v=z+z+2;
                bool impar=false;
                while (!(v&1)) {
                    impar=!impar;
                    v>>=1;
                }
                if ((v&3)==(impar ? 3U : 1U)) nueva.push_back(2*z+1);
                Natural d=(4*z-1)/3;
                if (d%4==1 && d>1 && (3*d+1)/4==z) nueva.push_back(d);
                Natural r=(3*z+1)/2;
                if (r%3==2 && (2*r-1)/3==z) nueva.push_back(r);
            }
            capa.swap(nueva);
        }
        return false;
    }
};

int main(int argc, char **argv) {
    if (argc!=3) throw std::invalid_argument("cadenas solucion");
    std::ifstream caminos(argv[1]), datos(argv[2]);
    Corto w, otro, c, critica;
    int g;
    std::size_t total=0, marcas=0;
    while (caminos>>w) {
        if (!(datos>>otro>>g>>critica) || w!=otro || g<22 || g>48)
            throw std::runtime_error("código o altura");
        Corte actual(g), antes(g-1);
        bool aparece=false;
        while (caminos>>c && c) {
            if (c%24!=17 || !actual.toca(c)) throw std::runtime_error("falta una activación");
            aparece=aparece || c==critica;
            ++marcas;
        }
        if (!caminos || !aparece || antes.toca(critica)) throw std::runtime_error("corte inferior");
        ++total;
    }
    if (!caminos.eof() || (datos>>w) || !datos.eof() || !total) throw std::runtime_error("tablas");
    std::cout<<total<<" cadenas, "<<marcas<<" marcas activas y "<<total<<" ausencias\n";
}
