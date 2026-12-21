// A. Calcular el complemento de cada una de las tres uniones.
// En las hojas ternarias se mantiene la primera profundidad que
// bloquea cada hoja. Se restauran sólo las cifras que cambiaron.
#include "semillasCorte.cpp"
#include "semillasRamas.cpp"
#include <fstream>
#include <iostream>
#include <map>
#include <omp.h>

namespace ColumnasCorte {
using namespace std;
using namespace SemillasCorte;
using Cuenta=array<int,15>;
using Vector=vector<Cuenta>;
using Cambios=SemillasRamas::Lista;
constexpr array<int,5> padres={65535,262143,327679,458751,524287};
SemillasRamas::Regla regla;
map<Lista,int> conjuntos;
vector<array<int,3>> usar;
array<Vector,5> saldos;

void leer(const char* nombre) {
    ifstream f(nombre);
    int i,k;
    while(f>>i) {
        Firma datos;
        for(auto& v:datos) {
            f>>k;
            v.resize(k);
            for(auto& [e,h]:v)f>>e>>h;
        }
        array<int,3> claves{};
        for(int marca=1;marca<=3;++marca) {
            Lista a=datos[2];
            for(int s=0;s<2;++s)if(marca&(1<<s))
                a.insert(a.end(),datos[s].begin(),datos[s].end());
            sort(a.begin(),a.end());
            a.erase(unique(a.begin(),a.end()),a.end());
            if(!a.empty()&&a[0].first<0)a=todas;
            claves[marca-1]=conjuntos.emplace(a,conjuntos.size()).first->second;
        }
        assert(i==int(usar.size()));
        usar.push_back(claves);
    }
    assert(f.eof());
}

struct Nivel {
    array<int,16> n{};
    size_t numero=0;
    bool llena=false;
};

void resolver(int i) {
    int r=padres[i],m=regla.tres[14];
    map<Par,Cambios> listas;
    vector<unsigned char> primera(m,15);
    vector<int> diario;
    vector<Nivel> etapas(1);
    etapas[0].n[15]=m;
    Lista anterior;
    saldos[i].resize(conjuntos.size());
    for(const auto& [a,id]:conjuntos) {
        if(a==todas)continue;
        size_t k=0;
        while(k<a.size()&&k<anterior.size()&&a[k]==anterior[k])++k;
        etapas.resize(k+1);
        while(diario.size()>etapas.back().numero) {
            int d=diario.back();
            diario.pop_back();
            primera[d/16]=d%16;
        }
        for(;k<a.size();++k) {
            Nivel b=etapas.back();
            if(!b.llena) {
                auto [u,nueva]=listas.try_emplace(a[k]);
                auto [e,h]=a[k];
                if(nueva)regla.continuar((N(r)<<e)+h,e,u->second);
                b.llena=!u->second[0].empty();
                if(!b.llena)for(int p=1;p<=14;++p) {
                    int salto=regla.tres[p];
                    for(int t:u->second[p])for(int y=t;y<m;y+=salto) {
                        int d=primera[y];
                        if(d<=p)continue;
                        diario.push_back(16*y+d);
                        --b.n[d]; ++b.n[p];
                        primera[y]=p;
                    }
                }
            }
            b.numero=diario.size();
            etapas.push_back(b);
        }
        anterior=a;
        if(etapas.back().llena)continue;
        int libres=m;
        for(int p=0;p<=14;++p) {
            libres-=etapas.back().n[p];
            int den=regla.tres[14-p];
            assert(libres>=0&&libres%den==0);
            saldos[i][id][p]=libres/den;
        }
    }
}
}

int main(int argc,char** argv) {
    using namespace ColumnasCorte;
    assert(argc==3);
    leer(argv[1]);
    int h=stoi(argv[2]);
    assert(h>=1&&h<=5);
    #pragma omp parallel for num_threads(h)
    for(int i=0;i<5;++i)resolver(i);
    cerr<<conjuntos.size()<<" uniones\n";
    for(int i=0;i<5;++i)for(auto a:usar) {
        for(int j=0;j<=14;++j) {
            if(j)cout<<' ';
            cout<<saldos[i][a[0]][j]<<' '<<saldos[i][a[1]][j]<<' '<<saldos[i][a[2]][j];
        }
        cout<<'\n';
    }
}
