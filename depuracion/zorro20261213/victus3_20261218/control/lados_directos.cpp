// Recuento independiente por propagación de los pesos de la tabla en 30.
// Se mueven los dos valores correspondientes al signo que aún se espera.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using N=uint64_t;
using Fila=vector<mp_limb_t>;

struct Precio {
    N tres=1,dos=1;
    void estimar(N y,int faltan,N a=1,N b=1){
        if(a*dos>b*tres){
            tres=a;
            dos=b;
        }
        if(faltan==0 || !y || !(y%3))return;
        N c=a;
        for(int r=0;r<faltan;++r)c*=3;
        if(c*dos<=2*b*tres)return;
        estimar(2*y,faltan,a,2*b);
        if(y%3==2)estimar((2*y-1)/3,faltan-1,3*a,2*b);
    }
    void unir(Precio q){
        if(q.tres*dos>q.dos*tres)*this=q;
    }
};

struct Modelo {
    int H,D,m=1,techo=0;
    vector<int> restos,minimos;
    vector<array<vector<int>,2>> pisos;
    vector<array<vector<tuple<int,int,int>>,2>> fuentes;

    Modelo(int h,int d):H(h),D(d) {
        if(d<1||d>6||h<30||h>8192)throw invalid_argument("Parámetros");
        for(int i=0;i<D;++i)m*=3;
        minimos.assign(H+1,H+1);
        pisos.resize(m);
        fuentes.resize(m);
        for(int c=1;c<m;++c)if(c%3){
            restos.push_back(c);
            Precio centro,iz,de;
            centro.estimar(c,D);
            iz.estimar(c/3,D-1);
            de.estimar(3*c+c%3,D+1);
            iz.tres*=3;
            de.dos*=3;
            for(int s:{0,1}){
                Precio p=centro;
                p.unir(s?de:iz);
                int w=0;
                mpz_class a=p.dos,b=p.tres;
                for(int j=0;j<=H;++j){
                    while(a<b) {a*=3;++w;}
                    pisos[c][s].push_back(w);
                    minimos[j]=min(minimos[j],w);
                    techo=max(techo,w);
                    b*=2;
                }
            }
            for(int bit:{0,1}){
                int y=bit?3*c+1:c;
                y=((y+y%2*m)/2)%m;
                for(int s:{0,1})fuentes[y][s].push_back({c,c%3==1?bit:s,bit});
            }
        }
    }
};

struct Dia {
    int minw,maxw,limbs;
    vector<array<Fila,2>> banda;
    Dia(const Modelo &p,int j):minw(p.minimos[j]),maxw(min(p.techo,25+j-30)),
        limbs((j+40)/GMP_NUMB_BITS+1),banda(p.m){
        assert(GMP_NAIL_BITS==0 && minw<=maxw);
        for(int c:p.restos)for(auto &f:banda[c])
            f.resize(long(limbs)*(maxw-minw+3));
    }
    mp_limb_t *celda(int c,int s,int w){
        assert(minw-1<=w && w<=maxw+1);
        return banda[c][s].data()+long(limbs)*(w-minw+1);
    }
    void alargar(){
        for(auto &v:banda)for(auto &f:v)if(!f.empty()){
            long n=maxw-minw+3;
            f.resize(n*(limbs+1));
            for(long i=n-1;i>=0;--i){
                auto p=f.begin()+i*limbs;
                if(i)copy_backward(p,p+limbs,p+limbs+i);
                f[i*(limbs+1)+limbs]=0;
            }
        }
        ++limbs;
    }
    void inicial(const Modelo &p,const char *tabla){
        ifstream f(tabla);
        string fila;
        getline(f,fila);
        int filas=0;
        while(getline(f,fila)){
            replace(fila.begin(),fila.end(),',',' ');
            istringstream r(fila);
            N a,w,centro,doble,l,b,v;
            r>>a>>w>>centro>>doble>>l>>b>>v;
            assert(r && centro+doble+l+b+v==221162348347ULL);
            N y=574085+1594323*a;
            int u=11;
            for(int j=16;j<30;++j){
                u+=int(y%2);
                y=(y%2?3*y+1:y)/2;
            }
            assert(w==N(u) && w<=25);
            int c=int(y%p.m);
            for(int s:{0,1})if(u>=p.pisos[c][s][30]){
                *celda(c,s,min(u,p.techo))+=v+(s?l:b);
            }
            ++filas;
        }
        assert(filas==1613);
    }
    void avanzar(const Modelo &p,int j,Dia &ant){
        if(ant.limbs<limbs)ant.alargar();
        assert(ant.limbs==limbs);
        for(int c:p.restos)for(int s:{0,1}){
            int base=p.pisos[c][s][j];
            if(base>maxw)continue;
            long u=long(maxw-base+1)*limbs;
            auto r=celda(c,s,base);
            auto &filas=p.fuentes[c][s];
            assert(!filas.empty());
            bool primero=true;
            for(auto [v,b,bit]:filas){
                auto entrada=ant.celda(v,b,base-bit);
                assert(maxw-bit<=ant.maxw+1);
                if(primero){
                    copy_n(entrada,u,r);
                    primero=false;
                }else{
                    auto lleva=mpn_add_n(r,r,entrada,u);
                    assert(!lleva);
                }
            }
        }
    }
    void cobrar(const Modelo &p,int j,mpz_class &suma){
        if(j<p.H && maxw<p.techo)return;
        int inicio=j==p.H?minw:p.techo;
        mpz_class total=0,v;
        for(int c:p.restos)for(int s:{0,1})for(int w=inicio;w<=maxw;++w){
            auto a=celda(c,s,w);
            mpz_import(v.get_mpz_t(),limbs,-1,sizeof(mp_limb_t),0,0,a);
            total+=v;
            fill_n(a,limbs,0);
        }
        suma+=total<<(p.H-j);
    }
};

int main(int argc,char **argv){
    if(argc!=4)return 2;
    Modelo p(stoi(argv[1]),stoi(argv[2]));
    Dia dia(p,30);
    dia.inicial(p,argv[3]);
    mpz_class suma=0;
    dia.cobrar(p,30,suma);
    for(int j=31;j<=p.H;++j){
        Dia sig(p,j);
        sig.avanzar(p,j,dia);
        sig.cobrar(p,j,suma);
        dia=move(sig);
        if(j%1024==0)cerr<<p.D<<' '<<j<<endl;
    }
    cout<<p.H<<','<<p.D<<','<<suma<<'\n';
}
