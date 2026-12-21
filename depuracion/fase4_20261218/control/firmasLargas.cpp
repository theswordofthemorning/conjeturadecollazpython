// Volver a utilizar las dos construcciones de F4-254 en una frontera
// más larga. Se retienen sólo los prefijos con continuaciones admisibles.
#include "semillasCorte.cpp"
#include "bandasCorte.cpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <omp.h>

namespace Largas {
using namespace std;
using namespace SemillasCorte;

// Al anteponer varios pares a una ruta parcial se pueden superar
// los 64 bits. El exponente máximo aquí es 47 y v no supera 39.
void invertir(const Tabla& t,int j,N x,int v,int s,int d,U y,Lista& f) {
    assert(0<=s&&s<=39&&d+s<=47);
    U paso=U(t.t[s])<<d;
    assert(0<y&&y<paso);
    if(paso<(N(1)<<j)||(paso==(N(1)<<j)&&y<x)){
        assert(y<x);
        f=todas;
        return;
    }
    if(!s){
        int e=d-j;
        assert(0<=e&&e<=9&&y%2==1);
        long long h=(long long)y-(long long)(x<<e);
        assert(3*abs(h)<=((v+6)<<e));
        for(int p=1;p<=16;++p){
            int k=63-__builtin_clzll(t.t[p])-e;
            if(k>=0)assert((y<<k)<=U(x)*t.t[p]);
        }
        f.emplace_back(e,int(h));
        return;
    }
    if(y%3==0)return;
    for(int k=y%3==2?1:2;d+k+s-1<=j+9;k+=2){
        U nuevo=(y<<k)-1;
        assert(nuevo%3==0);
        invertir(t,j,x,v,s-1,d+k,nuevo/3,f);
        if(f==todas)return;
    }
}

Firma listas(const Tabla& t,int j,N x) {
    N z=x;
    int w=0;
    for(int i=0;i<j;++i){
        w+=z%2;
        z=z%2?(3*z+1)/2:z/2;
        assert(z<(t.t[i+1]<<(j-i-1))&&t.t[w]>(N(2)<<i));
    }
    assert(16<=w&&w<=j&&z<t.t[w]&&z%3);
    Firma f;
    for(int g:{0,-1,1}){
        int l=g<0?0:g?1:2;
        N y=g<0?z/3:g?3*z+z%3:z;
        invertir(t,j,x,w+g,w+g,0,y,f[l]);
        sort(f[l].begin(),f[l].end());
        assert(adjacent_find(f[l].begin(),f[l].end())==f[l].end());
    }
    return f;
}

void hacer(int j,int hilos,const string& entrada,const string& salida){
    ifstream f(entrada);
    ofstream g(salida);
    Tabla t;
    BandasCorte::Tabla b;
    map<Firma,int> firmas;
    set<Par> semillas;
    N anterior=0;
    int cuenta=0,dobles=0;
    while(true){
        vector<N> origen;
        N a;
        string n,l,r;
        while(origen.size()<8192&&f>>a>>n>>l>>r){
            assert(anterior<a&&a%65536==65535&&a<(N(1)<<j)&&n!="0");
            assert(3*a>999*unsigned(j+2));
            anterior=a;
            origen.push_back(a);
        }
        if(origen.empty())break;
        vector<Firma> bloque(origen.size());
        #pragma omp parallel for num_threads(hilos) schedule(dynamic,32)
        for(int i=0;i<int(origen.size());++i){
            N x=origen[i];
            auto u=listas(t,j,x);
            assert(u==b.calcular(j,x));
            bloque[i]=move(u);
        }
        for(int i=0;i<int(origen.size());++i){
            ++cuenta;
            auto& u=bloque[i];
            if(u[2]==todas||(u[0]==todas&&u[1]==todas))++dobles;
            auto [it,alta]=firmas.emplace(u,firmas.size());
            cout<<origen[i]<<' '<<it->second<<'\n';
            if(!alta)continue;
            g<<it->second;
            for(const auto& fila:u){
                g<<' '<<fila.size();
                for(auto [e,h]:fila){
                    g<<' '<<e<<' '<<h;
                    if(e>=0)semillas.emplace(e,h);
                }
            }
            g<<'\n';
        }
    }
    assert(f.eof()&&cuenta>0&&g);
    cerr<<cuenta<<" prefijos, "<<firmas.size()<<" ternas, "<<semillas.size()
        <<" semillas, "<<dobles<<" inmediatas.\n";
}
}

int main(int argc,char** argv){
    assert(argc==5);
    int j=std::stoi(argv[1]),hilos=std::stoi(argv[2]);
    assert(34<=j&&j<=38&&1<=hilos&&hilos<=8);
    Largas::hacer(j,hilos,argv[3],argv[4]);
}
