// Red independiente sin exploración de bajadas. Las etiquetas son
// n+1 para Z=27n+20, y 0 para la hoja 1.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using N = std::uint64_t;

void exigir(bool valor,const char *motivo) {
    if (!valor) throw std::logic_error(motivo);
}

N paso(N a) {
    exigir(a && a<std::numeric_limits<N>::max()/4,"T fuera de rango");
    return (a&1) ? (3*a+1)/2 : a/2;
}

int limite(N a) {
    int dias=0;
    while (a!=1) {
        exigir(a && a<std::numeric_limits<N>::max()/4,"limite");
        if (!(a&1)) {
            a/=2;
            ++dias;
        } else if (a%4==1) {
            a=(3*a+1)/4;
            dias+=2;
        } else {
            int r=__builtin_ctzll(a+1);
            N impar=(a+1)>>r;
            if ((impar%4)==(r%2 ? 1u : 3u)) return dias+r;
            a/=2;
            ++dias;
        }
    }
    return dias;
}

N origen(int v) {
    N k=static_cast<N>(v/2);
    return (v&1) ? 81*k+20 : 9*k+2;
}

bool elegido(int v) {
    int k=v/2;
    if (!(v&1) && k%9==2) return false;
    return k%8==5 || k%8==7 || k%8==((v&1) ? 3 : 1) || v==0;
}

struct Red {
    std::vector<int> padre,tamano;
    std::unordered_map<N,int> contacto;
    N pasos=0,visitas=0,base=0;
    int maximo=0;
    explicit Red(int lados) : padre(lados),tamano(lados,1) {
        std::iota(padre.begin(),padre.end(),0);
        contacto.reserve(static_cast<std::size_t>(lados));
    }
    int grupo(int v) {
        while (padre[v]!=v) {
            padre[v]=padre[padre[v]];
            v=padre[v];
        }
        return v;
    }
    void conectar(N etiqueta,int v) {
        auto [it,nuevo]=contacto.emplace(etiqueta,v);
        if (nuevo) return;
        int a=grupo(v),b=grupo(it->second);
        if (a==b) return;
        if (tamano[a]<tamano[b]) std::swap(a,b);
        padre[b]=a;
        tamano[a]+=tamano[b];
    }
    void agregar(int v,int H) {
        N a=origen(v);
        int ultimo=H;
        bool alguno=false;
        for (int i=0;;++i) {
            if (i==H) {
                int l=limite(a);
                maximo=std::max(maximo,l);
                ultimo=H+l+2;
                pasos+=static_cast<N>(ultimo);
            }
            if (i>=2 && a%27==20) {
                conectar(a/27+1,v);
                ++visitas;
                alguno=true;
            }
            if (i==ultimo-2 && i>=H) {
                if (a==1 || a==5) {
                    conectar(0,v);
                    ++base;
                    alguno=true;
                } else exigir(a%36==26 || a%108==80,"final inesperado");
            }
            if (i==ultimo) break;
            a=paso(a);
        }
        exigir(alguno,"ninguna hoja");
    }
};

struct Fila {
    int eleg=-1,menor=-1,lados=0,hojas=0;
};

// Todas las referencias externas se leen después de completar la partición.
void verificar(Red &red,int h,int delta,const std::string &b,const std::string &g) {
    std::string sufijo=std::to_string(h);
    std::ifstream archivo(b+(delta ? "/plazo" : "/base")+sufijo);
    std::ifstream origenes(g+"/grupos"+sufijo);
    std::ifstream cambios(b+"/p"+sufijo+".raices");
    exigir(archivo && origenes && cambios,"inventarios");
    std::unordered_map<N,N> raices;
    std::unordered_map<N,Fila> esperado;
    std::unordered_map<int,Fila> resultado;
    N s,t,u,aux;
    int w,m,c,l,i,j;
    while (archivo>>s>>w>>m>>c>>l>>i>>j>>t>>u)
        exigir(esperado.emplace(s,Fila{w,m,c,l}).second,"sumidero doble");
    while (cambios>>s>>t) exigir(raices.emplace(s,t).second,"cambio doble");
    exigir(archivo.eof() && cambios.eof(),"formato");
    for (const auto &par:red.contacto) ++resultado[red.grupo(par.second)].hojas;
    int siguiente=-1;
    N suma=0;
    bool hay=bool(origenes>>siguiente>>s>>aux);
    for (int v=0;v<static_cast<int>(red.padre.size());++v) {
        int r=red.grupo(v);
        auto &f=resultado.at(r);
        if (f.menor<0) f.menor=v;
        if (f.eleg<0 && elegido(v)) f.eleg=v;
        ++f.lados;
        N e=1;
        if (hay && siguiente==v) {
            e=delta ? raices.at(s) : s;
            hay=bool(origenes>>siguiente>>s>>aux);
        }
        exigir(esperado.at(e).menor==f.menor,"partición por código");
        if (e!=1) ++suma;
    }
    exigir(!hay && origenes.eof(),"lados");
    exigir(resultado.size()==esperado.size(),"componentes");
    for (const auto &par:esperado) {
        const Fila &a=par.second;
        const Fila &f=resultado.at(red.grupo(a.menor));
        exigir(a.eleg==f.eleg && a.menor==f.menor && a.lados==f.lados && a.hojas==f.hojas,
               "totales de componente");
    }
    std::cout<<h<<' '<<delta<<' '<<red.padre.size()<<' '<<red.contacto.size()<<' '
             <<resultado.size()<<' '<<suma<<' '<<red.base<<' '<<red.visitas<<' '
             <<red.pasos<<' '<<red.maximo<<std::endl;
}

int main(int argc,char **argv) {
    if (argc!=5) throw std::invalid_argument("inicio fin inventarios grupos");
    int inicio=std::stoi(argv[1]),fin=std::stoi(argv[2]);
    exigir(13<=inicio && inicio<=fin && fin<=21,"altura");
    std::cout<<"h delta lados etiquetas componentes fuera_base con_hoja_uno visitas pasos max_limite\n";
    for (int h=inicio;h<=fin;++h) for (int delta:{0,5}) {
        int lados=4<<h,H=6*h/5+delta;
        Red red(lados);
        for (int v=0;v<lados;++v) red.agregar(v,H);
        verificar(red,h,delta,argv[3],argv[4]);
    }
}
