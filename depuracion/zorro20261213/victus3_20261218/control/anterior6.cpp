// Visitantes antes de la salida, agrupados por la fecha de confluencia.
// Recorrido con enteros físicos, una cifra de k por inversión impar nueva.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using namespace std;
using N=uint64_t;
using L=__uint128_t;
constexpr N n=1076885558738335ULL, A=3206175906594816ULL;
constexpr N X=5601506796893237ULL;
constexpr int maxQ=20;
struct Raiz { int j; L y; bool lado; };

struct Cuenta {
    int Q;
    N tres[maxQ+1]{1}, tot[maxQ+1]{}, nuevos[maxQ+1]{};
    int J[maxQ+1]{};
    vector<N> marcados;
    N suma=0;
    map<int,vector<Raiz>> raices;
    L trayecto[43]{n};

    explicit Cuenta(int q):Q(q) {
        assert(5<=Q && Q<=maxQ);
        for(int i=1;i<=Q;++i) {
            tres[i]=3*tres[i-1];
            while((L(1)<<(J[i]+1))<A*L(tres[i])) ++J[i];
        }
        assert(J[Q]-Q<=63);
        marcados.resize((tres[Q]+63)/64);
        for(int i=1;i<=42;++i) {
            L y=trayecto[i-1];
            trayecto[i]=y%2?(3*y+1)/2:y/2;
        }
        assert(trayecto[42]==X);
    }

    void cruzar(int q,int j,L y,N k) {
        // Objetivo y+2^j*v al escribir el parámetro inicial como k+3^q*v.
        assert(y>0 && y<(L(1)<<90));
        if((L(1)<<j)<A*L(tres[q])) {
            assert(y<n+A*L(k) && j==J[q]);
            ++tot[q];
            for(N i=k;i<tres[Q];i+=tres[q]) {
                N &u=marcados[i/64], b=N(1)<<(i%64);
                if(!(u&b)) {
                    ++suma;
                    ++nuevos[q];
                    u|=b;
                }
            }
            return;
        }
        if(q<Q) {
            for(;j-q<=J[Q]-Q;++j,y*=2) {
                int a=2-int(y%3);
                if(j%2) a=(a*2)%3;
                L u=y+(L(a)<<j);
                assert(u%3==2);
                cruzar(q+1,j+1,(2*u-1)/3,k+tres[q]*a);
            }
        }
    }

    void buscar(int e,int j,L y,int fecha=42,bool lado=false) {
        for(;j+e<=J[Q]-Q;++j,y*=2) {
            assert(y>0 && y<(L(1)<<90));
            if(!e) {
                raices[fecha].push_back({j,y,lado});
                return;
            }
            if(y%3==0) return;
            if(j<=42 && trayecto[42-j]==y) fecha=42-j;
            if(j==26 && y==3*trayecto[16]+2) lado=true;
            if(y%3==2) buscar(e-1,j+1,(2*y-1)/3,fecha,lado);
        }
    }

    void contar() {
        buscar(34,0,X);
        N previo=0, anterior=0;
        for(const auto &x:raices) {
            for(const auto &a:x.second) {
                assert(a.lado==(x.first==23));
                cruzar(0,a.j,a.y,0);
            }
            cout<<"sitio,"<<x.first<<','<<x.second.size()<<','<<suma-previo<<','<<suma<<'\n';
            previo=suma;
        }
        // Segundo orden de marcado para descontar la criba previa de los tres sitios en 16.
        fill(marcados.begin(),marcados.end(),0);
        suma=0;
        for(int i=1;i<=Q;++i) {
            cout<<"cifra,"<<i<<','<<tot[i]<<','<<nuevos[i]<<'\n';
            tot[i]=nuevos[i]=0;
        }
        for(bool antiguos:{true,false}) {
            for(const auto &x:raices)
                for(const auto &a:x.second)
                    if((x.first<=16 || a.lado)==antiguos) cruzar(0,a.j,a.y,0);
            if(antiguos) anterior=suma;
        }
        assert(suma==previo);
        cout<<"cobertura,"<<Q<<','<<tres[Q]<<','<<anterior<<','<<suma<<'\n';
    }
};

int main(int argc,char **argv) {
    if(argc!=2) return 2;
    Cuenta cuenta(stoi(argv[1]));
    cuenta.contar();
}
