// Tres listas de semillas en los prefijos de las 1359 cabeceras.
// A usa el árbol inverso por bits. B busca palabras en la ventana
// del valor inicial, con la tabla del control de la cabecera 65535.
#include "bandasCorte.cpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <omp.h>

namespace Casas {
using namespace std;
using BandasCorte::N;
using BandasCorte::U;
using BandasCorte::Firma;
using BandasCorte::Lista;
constexpr N piso=N(1)<<30;
struct Nodo {N z;int d,v;};

struct Inversa {
    array<N,41> tres{};
    Inversa(){
        tres[0]=1;
        for(int i=1;i<=40;++i)tres[i]=3*tres[i-1];
    }
    Lista pasos(int j,N x,N z,int w) const {
        Lista lista;
        vector<Nodo> pila={{z,0,w}};
        while(!pila.empty()){
            auto [y,d,v]=pila.back();
            pila.pop_back();
            if(d+v>j+9)continue;
            U valor=U(tres[v])<<d;
            if(valor<(N(1)<<j) || (valor==(N(1)<<j) && y<x)){
                assert(y>0 && y<x);
                return {{-1,0}};
            }
            if(!v){
                assert(0<y && y%2==1);
                int e=d-j;
                assert(0<=e&&e<=9);
                long long h=(long long)y-(long long)(x<<e);
                assert(3*abs(h)<=((w+j+5)<<e));
                for(int p=1;p<=16;++p){
                    int l=63-__builtin_clzll(tres[p])-e;
                    if(l>=0)assert((U(y)<<l)<U(x)*tres[p]);
                }
                lista.emplace_back(e,int(h));
                continue;
            }
            if(y%3==0)continue;
            assert(y<(N(1)<<62));
            if(d+v<j+9)pila.push_back({2*y,d+1,v});
            if(y%3==2)pila.push_back({(2*y-1)/3,d+1,v-1});
        }
        sort(lista.begin(),lista.end());
        assert(adjacent_find(lista.begin(),lista.end())==lista.end());
        return lista;
    }
    Firma obtener(int j,N x) const {
        N z=x;
        int w=0;
        for(int n=1;n<=j;++n){
            w+=z%2;
            z=z%2?(3*z+1)/2:z/2;
            assert(tres[w]>(N(1)<<n));
        }
        assert(0<z&&z%3 && w>=11);
        return {pasos(j,x,z/3,w-1),pasos(j,x,3*z+z%3,w+1),pasos(j,x,z,w)};
    }
};
}

int main(int argc,char**argv){
    using namespace Casas;
    assert(argc==5);
    int j=stoi(argv[1]),hilos=stoi(argv[2]);
    assert(16<=j&&j<=34&&1<=hilos&&hilos<=8);
    ifstream entrada(argv[3]);
    ofstream tabla(argv[4]);
    vector<N> datos;
    N a;
    string d,l,r;
    while(entrada>>a>>d>>l>>r){
        assert(a<(N(1)<<j)&&a%65536!=65535&&d!="0");
        datos.push_back(a);
    }
    assert(entrada.eof()&&!datos.empty());
    Inversa inv;
    BandasCorte::Tabla band;
    vector<Firma> firmas(datos.size());
    #pragma omp parallel for num_threads(hilos) schedule(dynamic,16)
    for(size_t i=0;i<datos.size();++i){
        N a=datos[i],x=(a<piso?a+(N(1)<<max(j,30)):a);
        assert(x>=piso && x<piso+(N(1)<<j));
        Firma f=inv.obtener(j,x);
        auto g=band.calcular(j,x);
        if(f!=g){
            cerr<<"Diferencia "<<j<<' '<<a<<endl;
            abort();
        }
        firmas[i]=move(f);
    }
    map<Firma,int> claves;
    set<pair<int,int>> semillas;
    for(size_t i=0;i<datos.size();++i){
        auto& a=firmas[i];
        auto [it,nuevo]=claves.emplace(a,claves.size());
        cout<<datos[i]<<' '<<it->second<<'\n';
        if(!nuevo)continue;
        tabla<<it->second;
        for(auto& fila:a){
            tabla<<' '<<fila.size();
            for(auto [e,h]:fila){
                tabla<<' '<<e<<' '<<h;
                if(e>=0)semillas.emplace(e,h);
            }
        }
        tabla<<'\n';
    }
    cerr<<datos.size()<<" prefijos, "<<claves.size()<<" ternas, "<<semillas.size()<<" semillas.\n";
}
