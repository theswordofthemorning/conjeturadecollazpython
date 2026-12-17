// Comparar dos redes anidadas. Se conserva el identificador de cada sumidero
// inicial, también cuando no tiene elegido o sale de la franja observada.
#include "sumideros.hpp"
#include <map>

struct Masa {
    int izquierdos=0, altos=0;
};

struct Estado {
    Calculo red;
    std::map<N,Masa> total;
    Estado(int h, int H) : red(h) {
        const int L=2<<h;
        for (int v=0; v<2*L; ++v) {
            N x=valor(v);
            for (int i=0; i<=H; ++i) {
                red.bajar(x);
                x=t(x);
            }
        }
        red.resolver();
        for (int v=0; v<2*L; ++v) {
            red.agregar(v);
            Masa &m=total[red.raiz(v)];
            if (!(v&1)) {
                ++m.izquierdos;
                if (4*valor(v)>N(9*L/16)) ++m.altos;
            }
        }
        red.informe(h,H);
    }
    N fondo(N s) const {
        auto i=red.datos.find(s);
        return i==red.datos.end() ? s : i->second.raiz;
    }
};

N indiceFuente(N s) {
    if (s==1) throw std::logic_error("la base no tiene fuente");
    __uint128_t f=s;
    ++f;
    while (f%2==0) f=f/2*3;
    if (f%36!=27 || f>std::numeric_limits<N>::max()) throw std::overflow_error("fuente");
    N n=N(f)/36;
    if (elegir(16*n+11)!=s) throw std::logic_error("terminal");
    return n;
}

N siguiente(const Estado &base, N s) {
    return s==1 ? 1 : base.fondo(elegir(18*indiceFuente(s)+13));
}

void inventario(const Estado &e, const std::string &ruta) {
    std::ofstream f(ruta);
    for (auto [s,m]: e.total) {
        const Datos &r=e.red.datos.at(s);
        N a=siguiente(e,s), b=siguiente(e,a);
        f<<s<<" "<<r.primero<<" "<<r.menor<<" "<<r.lados<<" "<<r.hojas<<" "
         <<m.izquierdos<<" "<<m.altos<<" "<<a<<" "<<b<<"\n";
    }
    f.close();
    if (!f) throw std::runtime_error("inventario");
}

void cambio(const Estado &a, const Estado &b, const std::string &ruta) {
    std::map<N,N> nuevas;
    for (auto &par:b.red.datos) {
        N s=par.first;
        const Datos &u=par.second;
        auto i=a.red.datos.find(s);
        if (i!=a.red.datos.end() && i->second.siguiente) {
            if (u.siguiente!=i->second.siguiente) throw std::logic_error("cambio de selector");
        } else if (u.siguiente) {
            N v=a.fondo(u.siguiente);
            if (v!=siguiente(a,s)) throw std::logic_error("destino");
            nuevas.emplace(s,v);
        }
    }
    if (nuevas.size()+a.red.enlaces!=b.red.enlaces) throw std::logic_error("pérdida");
    std::ofstream f(ruta);
    for (auto [s,v]:nuevas) f<<s<<" "<<v<<"\n";
    f.close();
    if (!f) throw std::runtime_error("incremento");
    std::ofstream g(ruta+".raices");
    for (const auto &par:a.total) {
        N s=par.first;
        if (b.fondo(s)!=b.red.raiz(a.red.datos.at(s).menor)) throw std::logic_error("origen");
        g<<s<<" "<<b.fondo(s)<<"\n";
    }
    g.close();
    if (!g) throw std::runtime_error("imágenes");
}

int main(int argc, char **argv) {
    if (argc!=4) throw std::invalid_argument("inicio fin directorio");
    int ini=std::stoi(argv[1]), fin=std::stoi(argv[2]);
    if (ini<13 || ini>=fin || fin>21) throw std::invalid_argument("dominio");
    std::string ruta=std::string(argv[3])+"/";
    Estado previo(ini,6*ini/5);
    for (int h=ini; h<=fin; ++h) {
        std::string num=std::to_string(h);
        inventario(previo,ruta+"base"+num);
        {
            Estado amplio(h,6*h/5+5);
            inventario(amplio,ruta+"plazo"+num);
            cambio(previo,amplio,ruta+"p"+num);
        }
        if (h<fin) {
            Estado amplio(h+1,6*(h+1)/5);
            cambio(previo,amplio,ruta+"a"+num);
            previo=std::move(amplio);
        }
    }
}
