// B. Invertir desde las progresiones trasladadas y mantener en cada
// nivel las tres marcas por separado. No se preparan uniones de semillas.
#include "progresionRamas.cpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <omp.h>
namespace ContrasteCorte {
using namespace std;
using namespace ProgresionRamas;
using Elemento=tuple<int,int,int>;
using Clave=vector<Elemento>;
using Totales=array<array<int,8>,15>;
using Tres=array<int,3>;
using Fila=array<Tres,15>;
Paso regla;
map<Clave,int> claves;
array<vector<Fila>,5> salidas;

void leer(const char* ruta) {
    ifstream f(ruta);
    int i;
    while(f>>i) {
        Clave u;
        for(int grupo:{1,2,4}) {
            int n;
            f>>n;
            while(n--) {
                int e,h;
                f>>e>>h;
                u.emplace_back(e,h,grupo);
            }
        }
        sort(u.begin(),u.end());
        assert(i==int(claves.size()));
        assert(claves.emplace(move(u),i).second);
    }
    assert(f.eof());
}

struct Nivel {
    Totales conteos{};
    int fijas=0;
    size_t cuantas=0;
};

void calcular(int padre,int indice) {
    map<pair<int,int>,Lista> reglas;
    vector<unsigned char> estado(regla.pot[15]/2);
    vector<int> modificado;
    vector<Nivel> pasos(1);
    for(int p=0;p<=14;++p)pasos[0].conteos[p][0]=regla.pot[p];
    Clave anterior;
    salidas[indice].resize(claves.size());
    for(const auto& [v,id]:claves) {
        size_t t=0;
        while(t<anterior.size()&&t<v.size()&&anterior[t]==v[t])++t;
        pasos.resize(t+1);
        while(modificado.size()>pasos[t].cuantas) {
            int x=modificado.back();
            modificado.pop_back();
            estado[x/8]=x%8;
        }
        for(;t<v.size();++t) {
            auto [e,h,g]=v[t];
            Nivel c=pasos.back();
            if(e<0)c.fijas|=g;
            if(!(c.fijas&g)) {
                auto [it,alta]=reglas.try_emplace(pair{e,h});
                if(alta) {
                    U y=(U(padre)<<e)+h;
                    regla.invertir(padre,y,base<<e,0,0,16,it->second);
                }
                const auto& a=it->second;
                if(!a[0].empty())c.fijas|=g;
                else for(int b=1;b<=14;++b) {
                    if(a[b].empty())continue;
                    int m=regla.pot[b];
                    for(int j=b;j<=14;++j) {
                        int n=regla.pot[j],inicio=n/2;
                        for(int u:a[b])for(int s=inicio+u;s<inicio+n;s+=m) {
                            int k=estado[s];
                            if(k&g)continue;
                            modificado.push_back(s*8+k);
                            c.conteos[j][k]--;
                            estado[s]|=g;
                            c.conteos[j][k|g]++;
                        }
                    }
                }
            }
            c.cuantas=modificado.size();
            pasos.push_back(c);
        }
        anterior=v;
        for(int j=0;j<15;++j) {
            array<int,8> cuenta{};
            for(int k=0;k<8;++k)cuenta[k|pasos.back().fijas]+=pasos.back().conteos[j][k];
            salidas[indice][id][j]={cuenta[0]+cuenta[2],cuenta[0]+cuenta[1],cuenta[0]};
        }
    }
}
}
int main(int argc,char** argv) {
    using namespace ContrasteCorte;
    assert(argc==4);
    leer(argv[1]);
    int h=stoi(argv[2]);
    assert(h>=1&&h<=5);
    ifstream padres(argv[3]);
    vector<int> fila;
    int r;
    while(padres>>r) {
        int x;
        for(int i=0;i<4;++i)padres>>x;
        if(r%65536==65535)fila.push_back(r);
    }
    sort(fila.begin(),fila.end());
    assert(padres.eof() && fila.size()==5);
    #pragma omp parallel for num_threads(h)
    for(int i=0;i<5;++i) {
        calcular(fila[i],i);
    }
    for(const auto& v:salidas)for(auto f:v) {
        for(int i=0;i<15;++i) {
            if(i)cout<<' ';
            cout<<f[i][0]<<' '<<f[i][1]<<' '<<f[i][2];
        }
        cout<<'\n';
    }
}
