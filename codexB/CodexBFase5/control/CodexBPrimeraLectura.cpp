// Codex B. Primera capa completa en E45 para cada P_r(0).
// No usa comprobaciones de convergencia fuera de la bola.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using N=std::uint64_t;
using G=__uint128_t;
constexpr int M=589824, K=45, L=1594323;  // 3^13
constexpr N MAX=std::numeric_limits<N>::max();
void exige(bool b) {
    if (!b) throw std::runtime_error("Certificado de la primera capa inválido");
}
N paso(N x) {
    if (!(x&1)) return x/2;
    exige(x<=(MAX-1)/3);
    return (3*x+1)/2;
}
struct Coord {
    int d,p;
    bool operator!=(Coord other) const { return d!=other.d || p!=other.p; }
};
int tabla[181][181];
void prepara() {
    // Signo de 2^d/3^p - 1 para diferencias en [-90,90].
    G r=1;
    for (int p=0;p<=90;++p) {
        for (int d=-90;d<=90;++d) {
            int s=(d<0) ? -1 : ((G(1)<<d)>r ? 1 : ((G(1)<<d)==r ? 0 : -1));
            tabla[d+90][p+90]=s;
            tabla[90-d][90-p]=-s;
        }
        if (r<=(G(1)<<90)) r*=3;
    }
}
bool mas(Coord a, Coord b) {
    int d=a.d-b.d,p=a.p-b.p;
    exige(-90<=d && d<=90 && -90<=p && p<=90);
    return tabla[d+90][p+90]>0;
}
struct Padre { N r,z,m; int p; };
std::vector<Padre> padres;
int indice[L];
bool W[M];
std::vector<int> proximos;
void fuente(const char* archivo) {
    std::fill_n(indice,L,-1);
    std::ifstream f(archivo);
    std::string linea;
    while (std::getline(f,linea)) {
        N x;
        std::istringstream s(linea);
        exige(bool(s>>x) && x<M && x%4==3 && !W[x]);
        W[x]=true;
        N z=x, m=9;
        int p=0;
        for (int i=0;i<16;++i) {
            if (z%2) {++p;m*=3;}
            z=paso(z);
        }
        exige(p>=11 && p<=16 && z<m && m%L==0);
        proximos.push_back(indice[z%L]);
        indice[z%L]=int(padres.size());
        padres.push_back({x,z,m,p});
    }
    exige(padres.size()==6800);
}

// Por debajo de 16 se retrocede paso a paso. Para las otras
// fechas, T^16(P_r(t))=z_r+3^(p_r+2)t. Los 6800 residuos se
// indexan por los trece primeros tritos. Se recorren las colisiones.
struct Visita { N y; int j,p; };
using Lista=std::vector<Visita>;
std::unordered_map<N,Lista> memo;
void inversa(N z,int j,int p,Lista& out) {
    if (j<16 && W[z%M]) out.push_back({z,j,p});
    for (int id=indice[z%L];id>=0;id=proximos[id]) {
        const Padre& a=padres[id];
        if (z%a.m!=a.z) continue;
        N t=z/a.m;
        exige(t<=(MAX-a.r)/M);
        out.push_back({a.r+M*t,j+16,p+a.p});
    }
    if (j==K-16) return;
    exige(z<=MAX/2);
    inversa(2*z,j+1,p,out);
    if (z%3==2) inversa((2*z-1)/3,j+1,p+1,out);
}
const Lista& entradas(N z) {
    auto p=memo.try_emplace(z);
    Lista& a=p.first->second;
    if (p.second) {
        inversa(z,0,0,a);
        std::sort(a.begin(),a.end(),[](auto u,auto v){
            return u.j<v.j || (u.j==v.j && u.y<v.y);
        });
    }
    return a;
}

struct Rama { N y; int i,j; Coord c; };
struct Sitio { Coord c,maximo,previo; N origen; bool hay_previo; };
struct Prueba { Rama a{},b{}; int fecha=-1; };
void analiza(N x) {
    std::map<N,Rama> rutas;
    std::unordered_map<N,Sitio> sitios;
    sitios.reserve(40000);
    int p=0,H=K,distintas=0,visitas=0;
    Prueba testigo;
    auto compara=[&](Rama a,Rama b,int fecha) {
        exige(a.y<b.y);
        if (testigo.fecha<0 && mas(a.c,b.c)) testigo={a,b,fecha};
    };
    std::map<N,int> vistos;
    int repetido=-1;
    N z=x;
    for (int i=0;i<=2*K;++i) {
        if (!vistos.emplace(z,i).second && repetido<0) repetido=i;
        if (i<=K) {
            for (Visita v:entradas(z)) {
                ++visitas;
                H=std::max(H,i+K-v.j);
                Rama a{v.y,i,v.j,{v.j-i,v.p-p}};
                auto g=rutas.emplace(v.y,a);
                if (!g.second) {
                    if (a.c!=g.first->second.c) ++distintas;
                    continue;
                }
                auto it=g.first;
                if (it!=rutas.begin()) compara(std::prev(it)->second,a,i);
                if (std::next(it)!=rutas.end()) compara(a,std::next(it)->second,i);
            }
        }
        if (i==2*K) break;
        p+=int(z%2);
        z=paso(z);
    }
    exige(rutas.count(x)==1);
    // Cada posible arista inducida aparece al agrupar por su
    // destino z. Se comprueban la consistencia de sus dos
    // coordenadas y las inversiones entre orígenes distintos.
    bool cierre=false, directa=false;
    int bajada=0;
    z=x;
    for (int i=1;i<=90;++i) {
        z=paso(z);
        if (z<x) { bajada=i; break; }
    }
    for (const auto& t:rutas) {
        Rama a=t.second;
        N y=a.y;
        int w=0;
        for (int j=0;j<=K;++j) {
            Coord c{a.c.d-j,a.c.p-w};
            Coord precio{j,w};
            auto h=sitios.try_emplace(y,Sitio{c,precio,precio,a.y,false});
            if (!h.second) {
                auto& sit=h.first->second;
                if (c!=sit.c) cierre=true;
                // En una vuelta puede visitarse y varias veces desde
                // el mismo origen. Para la comparación estricta sólo
                // valen los máximos de orígenes anteriores.
                if (sit.origen!=a.y) {
                    sit.previo=sit.maximo;
                    sit.hay_previo=true;
                    sit.origen=a.y;
                }
                if (sit.hay_previo && mas(sit.previo,precio)) directa=true;
                if (mas(precio,sit.maximo)) sit.maximo=precio;
            }
            if (j==K) break;
            w+=int(y%2);
            y=paso(y);
        }
    }
    bool ciclo=(repetido>=0 && repetido<=H);
    exige(ciclo==(cierre || distintas>0));
    // Cuando hay una vuelta, para el mínimo manda el conflicto
    // de coordenadas. El primer par usa la primera etiqueta de cada punto.
    int minimo=ciclo && repetido<=K ? 0 : (ciclo || testigo.fecha>=0 ? 1 : 2);
    auto escribe=[](Rama a) { std::cout<<","<<a.y<<","<<a.i<<","<<a.j; };
    std::cout<<x<<","<<minimo<<","<<rutas.size()<<","<<visitas<<","<<H<<","
             <<(ciclo ? repetido : -1)<<","<<(distintas>0)<<","<<cierre<<","
             <<directa<<","<<bajada<<","<<testigo.fecha;
    escribe(testigo.a);escribe(testigo.b);std::cout<<"\n";
}
}

int main(int argc,char** argv) {
    exige(argc>=2);
    fuente(argv[1]);
    prepara();
    std::cout<<"x,minimo_truncado,vertices,citas,alcance,vuelta,conflicto_centro,"
                "conflicto_borde,arista_estricta,bajada_90,fecha_par,a,ia,ja,b,ib,jb\n";
    if (argc==2) {
        for (const auto& p:padres) analiza(p.r);
    } else {
        for (int i=2;i<argc;++i) {
            N x=std::stoull(argv[i]);
            exige(W[x%M]);
            analiza(x);
        }
    }
}
