// Busca un prefijo concreto por padre. No presupone el resultado del piloto.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

using N=uint64_t;
using E=__uint128_t;
constexpr N PASO=589824, M=PASO<<11;
constexpr N uno=1000000000000ULL, limite=420000000000ULL;
constexpr int fin=41;
struct Raiz { E y; int j; };
struct Tabla {
    N completo[15]{}, frontera[22]{}, altos[22]{}, tres[22]{1};
    N cuenta[36]{}, negativos[36]{};
    vector<pair<N,int>> cortas;

    void desviar(N z,int r) {
        assert(z>1 && z%2 && z<=(N(1)<<r));
        ++cuenta[r];
        if(r<21)cortas.push_back({z,r});
        if(z%3==0)return;
        for(int b=(z%3==2);r+b<36;b+=2) {
            N u=(z<<(b+1))+1;
            assert(!(u%3));
            desviar(u/3,r+b);
        }
    }

    explicit Tabla(const char *ruta) {
        for(int i=1;i<=21;++i)tres[i]=tres[i-1]*3;
        ifstream f(ruta);
        char tipo;
        int i;
        N n;
        while(f>>tipo>>i>>n) {
            assert(i>=0 && i<36);
            if(tipo=='c'){assert(i<=14);completo[i]=n;}
            else if(tipo=='f'){assert(i<=21);frontera[i]=n;}
            else if(tipo=='n')negativos[i]=n;
            else {assert(tipo=='a' && i<=21);altos[i]=n;}
        }
        for(int r=2;r<36;r+=2)desviar(((N(1)<<(r+1))+1)/3,r);
        for(int r=0;r<36;++r)assert(cuenta[r]==negativos[r]);
        assert(cortas.size()==1675 && altos[20] && altos[21]);
    }
};

struct Candidato {
    const Tabla &p;
    N n;
    vector<Raiz> raices;
    vector<uint8_t> marcas;
    N bruto=0;

    Candidato(const Tabla &t,N a):p(t),n(a) {}

    N recorrer(E y,int e,int j) {
        assert(y && y<(E(1)<<78) && j+e<=fin);
        if((E(p.tres[e])<<j)<M || y<n) return uno;
        if(!e) {
            assert(31<=j && j<=fin && p.completo[j-27]);
            if(j<=38)raices.push_back({y,j});
            return p.completo[j-27];
        }
        if(y%3==0)return 0;
        if(j+e==fin)return p.frontera[e];
        N s=0;
        if(y%3==2)s=recorrer((2*y-1)/3,e-1,j+1);
        if(s>=limite)return s;
        return s+recorrer(2*y,e,j+1);
    }

    N sitio(N y,int e) {
        N suma=p.altos[e]+recorrer(y,e,0);
        for(auto [z,r]:p.cortas) {
            if(suma>=limite)break;
            if(r+e<fin)suma+=recorrer((E(y+1)<<r)-z,e,r);
        }
        return suma;
    }

    void cruces(int j,E y,int q,N k,int Q,int maxj) {
        if((E(1)<<j)<M*E(p.tres[q])) {
            bruto+=p.tres[Q-q];
            for(N i=k;i<p.tres[Q];i+=p.tres[q])marcas[i]=1;
            return;
        }
        if(q<Q) {
            for(;j-q<=maxj;++j,y*=2) {
                int a=2-int(y%3);
                if(j%2)a=(2*a)%3;
                E u=y+(E(a)<<j);
                assert(u%3==2);
                cruces(j+1,(2*u-1)/3,q+1,k+p.tres[q]*a,Q,maxj);
            }
        }
    }

    void resumir(N a,N b,N x,N centro,N lado) {
        N unionQ=0, cota=centro+lado;
        int cifras=0;
        for(int Q:{10,14}) {
            if(3*cota<uno)break;
            cifras=Q;
            int maxj=0;
            while((E(1)<<(maxj+Q+1))<M*E(p.tres[Q]))++maxj;
            assert(maxj<=38 && maxj<fin);
            bruto=0;
            marcas.assign(p.tres[Q],0);
            for(auto [y,j]:raices)if(j<=maxj)cruces(j,y,0,0,Q,maxj);
            unionQ=count(marcas.begin(),marcas.end(),uint8_t(1));
            assert(unionQ<=bruto);
            N pago=E(uno)*(bruto-unionQ)/p.tres[Q];
            assert(pago<=centro+lado);
            cota=centro+lado-pago;
        }
        cout<<a<<','<<b<<','<<n<<','<<x<<','<<(x-2)/3<<','<<centro<<','<<lado
            <<','<<cifras<<','<<bruto<<','<<unionQ<<','<<cota<<'\n';
    }
};

bool seleccionar(const Tabla &tabla,N a) {
    for(N b=2;b<2048;++b) {
        N n=a+PASO*b, x=n;
        int w=0;
        for(int i=0;i<27;i++) {
            w+=x%2;
            x=(x%2 ? 3*x+1:x)/2;
        }
        if(w!=18 || x%3!=2 || x%27==26 || 9*(x/3)<8*n || x/3>=n)continue;
        Candidato c(tabla,n);
        N centro=c.sitio(x,20);
        if(centro>=limite)continue;
        N lado=c.sitio(3*x+2,21);
        if(centro+lado>=limite)continue;
        c.resumir(a,b,x,centro,lado);
        return true;
    }
    return false;
}

int main(int argc,char **argv) {
    if(argc!=3)return 2;
    Tabla t(argv[1]);
    ifstream f(argv[2]);
    string linea;
    int filas=0;
    cout<<"padre,b,n,X,m,centro,derecho,Q,bruto,union,cota\n";
    while(getline(f,linea)) {
        istringstream g(linea);
        N a;
        if(!(g>>a) || !seleccionar(t,a))return 1;
        ++filas;
    }
    assert(filas==6800);
}
