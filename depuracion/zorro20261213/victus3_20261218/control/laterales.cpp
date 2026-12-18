// Dos conteos disjuntos en cada estado. El signo indica qué lado
// se reúne con el centro al seguir los bits hasta la primera decisión.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Palabra=mp_limb_t;

struct Precio {
    int e=0,k=0;
};

struct Datos {
    int h,d,modulo,fin=0;
    vector<int> tres{1},indice,restos,par,impar,bajo;
    array<vector<vector<int>>,2> umbral;

    vector<Precio> precios(int r) {
        vector<Precio> p(tres[r]);
        // Cada palabra física 2^k y=3^e x+b da y=b/2^k módulo 3^e.
        for(int k=1;(1<<k)<tres[r];++k)for(int bits=0;bits<(1<<k);++bits){
            int e=0,b=0;
            for(int j=0;j<k;++j)if(bits>>j&1){
                b=3*b+(1<<j);
                ++e;
            }
            if(e>r || (1<<k)>=tres[e])continue;
            int c=b%tres[e];
            for(int i=0;i<k;++i)c=(c+(c%2)*tres[e])/2;
            for(int y=c;y<tres[r];y+=tres[e]){
                if((tres[e]<<p[y].k)>(tres[p[y].e]<<k))p[y]={e,k};
            }
        }
        return p;
    }

    Datos(int H,int D):h(H),d(D) {
        if(d<1||d>6||h<30||h>8192)throw invalid_argument("rango");
        for(int j=1;j<=d+1;++j)tres.push_back(3*tres.back());
        modulo=tres[d];
        indice.resize(modulo,-1);
        for(int c=0;c<modulo;++c)if(c%3){
            indice[c]=int(restos.size());
            restos.push_back(c);
        }
        bajo.resize(h+1);
        mpz_class x=1;
        for(int j=1;j<=h;++j){
            bajo[j]=bajo[j-1];
            if(int(mpz_sizeinbase(x.get_mpz_t(),2))<=j){
                ++bajo[j];
                x*=3;
            }
        }
        auto l=precios(d-1), centro=precios(d), r=precios(d+1);
        auto mitad=[&](int v){return indice[((v+(v%2)*modulo)/2)%modulo];};
        for(int c:restos){
            par.push_back(mitad(c));
            impar.push_back(mitad(3*c+1));
            for(int s:{0,1}){
                auto u=centro[c],v=s?r[3*c+c%3]:l[c/3];
                umbral[s].emplace_back(h+1);
                for(int j=16;j<=h;++j){
                    int piso=max(bajo[j-u.k]+u.e,bajo[j-v.k]+v.e+(s?-1:1));
                    assert(bajo[j]<=piso && piso<=j);
                    umbral[s].back()[j]=piso;
                    fin=max(fin,piso);
                }
            }
        }
    }
};

struct Capa {
    int j,inf,sup,palabras;
    vector<array<vector<Palabra>,2>> tabla;

    Capa(const Datos &p,int reloj):j(reloj),inf(p.bajo[j]-1),sup(min(j,p.fin+1)),
        palabras((p.h-j)/GMP_NUMB_BITS+1),tabla(p.restos.size()){
        assert(GMP_NAIL_BITS==0);
        for(auto &v:tabla)for(auto &a:v)a.resize(long(sup-inf+1)*palabras);
    }
    Palabra *dato(int c,int s,int w){
        assert(inf<=w && w<=sup);
        return tabla[c][s].data()+long(w-inf)*palabras;
    }
    mpz_class valor(const Datos &p,int c,int s,int w){
        if(w<p.umbral[s][c][j])return 0;
        if(w>=p.fin)return mpz_class(1)<<(p.h-j);
        mpz_class x;
        mpz_import(x.get_mpz_t(),palabras,-1,sizeof(Palabra),0,0,dato(c,s,w));
        return x;
    }
    void ampliar(){
        for(auto &v:tabla)for(auto &a:v){
            a.resize(long(sup-inf+1)*(palabras+1));
            for(long w=sup-inf;w>=0;--w){
                auto q=a.begin()+w*palabras;
                if(w)copy_backward(q,q+palabras,q+palabras+w);
                a[w*(palabras+1)+palabras]=0;
            }
        }
        ++palabras;
    }
    void iniciar(const Datos &p){
        assert(p.h==j && palabras==1);
        for(int c=0;c<int(tabla.size());++c)for(int s:{0,1})
            for(int w=p.umbral[s][c][j];w<=sup;++w)*dato(c,s,w)=1;
    }
    void atras(const Datos &p,Capa &sig){
        if(sig.palabras!=palabras)sig.ampliar();
        assert(sig.j==j+1 && sig.palabras==palabras);
        int alto=min(j,p.fin);
        for(int c=0;c<int(tabla.size());++c)for(int s:{0,1}){
            int a=p.par[c], b=p.impar[c], piso=p.umbral[s][c][j];
            assert(piso<=alto);
            long n=long(alto-piso+1)*palabras;
            Palabra *x,*y;
            if(p.restos[c]%3==1){
                int hijo=s?b:a;
                x=sig.dato(hijo,0,piso+s);
                y=sig.dato(hijo,1,piso+s);
            }else{
                x=sig.dato(a,s,piso);
                y=sig.dato(b,s,piso+1);
            }
            auto lleva=mpn_add_n(dato(c,s,piso),x,y,n);
            assert(!lleva);
            if(sup>alto)copy_n(dato(c,s,alto),palabras,dato(c,s,alto+1));
        }
    }
    void serie(const Datos &p,ostream &salida){
        if(j<45 || p.d!=6)return;
        const int cs[]={380,479,263,668};
        int y=j>=49?182:cs[j-45],w=j-16,c=p.indice[y];
        assert(c>=0);
        salida<<j<<','<<w<<','<<y<<','<<valor(p,c,0,w)+valor(p,c,1,w)<<'\n';
    }
    void emitir(const Datos &p){
        assert(j==16 || j==30);
        ofstream f("laterales-"+to_string(p.h)+"-"+to_string(p.d)+"-"+to_string(j)+".csv");
        f.exceptions(ios::failbit|ios::badbit);
        f<<"w,c,elige_izquierdo,elige_derecho\n";
        for(int c=0;c<int(tabla.size());++c)for(int w=(j==16?11:19);w<=(j==16?16:25);++w)
            f<<w<<','<<p.restos[c]<<','<<valor(p,c,0,w)<<','<<valor(p,c,1,w)<<'\n';
        f.close();
    }
};

int main(int argc,char **argv){
    if(argc!=3)return 2;
    Datos p(stoi(argv[1]),stoi(argv[2]));
    ofstream serie;
    if(p.d==6){
        serie.open("banda-"+to_string(p.h)+".csv");
        serie.exceptions(ios::failbit|ios::badbit);
        serie<<"j,w,c,doble\n";
    }
    Capa sig(p,p.h);
    sig.iniciar(p);
    sig.serie(p,serie);
    if(p.h==30)sig.emitir(p);
    for(int j=p.h-1;j>=16;--j){
        Capa f(p,j);
        f.atras(p,sig);
        if(j==30 || j==16)f.emitir(p);
        if(j%1024==0)cerr<<p.d<<' '<<j<<endl;
        f.serie(p,serie);
        sig=move(f);
    }
    if(serie.is_open())serie.close();
}
