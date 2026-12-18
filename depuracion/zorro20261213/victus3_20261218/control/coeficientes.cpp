// Transferencia de la criba a plazo largo desde cada estado de la fecha 30.
// Una fila contigua de enteros de anchura fija permite sumar por bloques.
// Los dos coeficientes emitidos se expresan en medias palabras.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using N=uint64_t;
using Palabra=mp_limb_t;
using Fila=vector<Palabra>;
using Lados=array<mpz_class,13>;
constexpr int maxD=6;

struct Datos {
    int h,d,modulo=1,fin=0;
    vector<int> tres, indice, restos, par, impar, bajo;
    vector<vector<int>> umbral;
    Datos(int plazo,int prof):h(plazo),d(prof) {
        if (d<0 || d>maxD || h<30 || h>8192) throw invalid_argument("Fuera de rango");
        tres.push_back(1);
        for (int i=1;i<=maxD;++i) tres.push_back(3*tres.back());
        modulo=tres[max(1,d)];
        indice.resize(modulo,-1);
        for (int v=0;v<modulo;++v) if (v%3) {
            indice[v]=int(restos.size());
            restos.push_back(v);
        }
        bajo.resize(h+1);
        mpz_class a=1;
        for (int j=1;j<=h;++j) {
            bajo[j]=bajo[j-1];
            if (int(mpz_sizeinbase(a.get_mpz_t(),2))<=j) {
                a*=3;
                ++bajo[j];
            }
        }
        // Enumerar las palabras hacia delante, elegir la mejor ganancia en cada resto.
        vector<int> pp(modulo),tt(modulo);
        for (int k=1;(1<<k)<tres[d];++k) for (int codigo=0;codigo<(1<<k);++codigo) {
            int e=0,r=0;
            for (int i=0;i<k;++i) if ((codigo>>i)&1) {
                e=3*e+(1<<i);
                ++r;
            }
            if (r>d || tres[r]<=(1<<k)) continue;
            int c=e%tres[r];
            for (int i=0;i<k;++i) c=(c+(c%2)*tres[r])/2;
            for (int v=c;v<modulo;v+=tres[r]) {
                if ((tres[r]<<tt[v])>(tres[pp[v]]<<k)) {
                    pp[v]=r;
                    tt[v]=k;
                }
            }
        }
        auto mitad=[&](int z){return indice[((z+(z%2)*modulo)/2)%modulo];};
        for (int v:restos) {
            par.push_back(mitad(v));
            impar.push_back(mitad(3*v+1));
            umbral.emplace_back(h+1);
            for (int j=16;j<=h;++j)
                umbral.back()[j]=bajo[j-tt[v]]+pp[v];
            fin=max(fin,umbral.back()[h]);
        }
    }
};

struct Capa {
    int j,inf,sup,palabras;
    vector<Fila> tabla;
    vector<Lados> lado;
    Capa(const Datos &p,int reloj): j(reloj),inf(p.bajo[j]-1),sup(min(j,p.fin+1)),
        palabras((p.h-j)/GMP_NUMB_BITS+1), tabla(p.restos.size()), lado(p.restos.size()) {
        assert(GMP_NAIL_BITS==0);
        for (auto &v:tabla) v.resize(long(sup-inf+1)*palabras);
    }
    Palabra *dato(int c,int w) {
        assert(inf<=w && w<=sup);
        return tabla[c].data()+long(w-inf)*palabras;
    }
    void poner(mpz_class &v,int c,int w) {
        mpz_import(v.get_mpz_t(),palabras,-1,sizeof(Palabra),0,0,dato(c,w));
    }
    void ampliar() {
        for (auto &v:tabla) {
            v.resize(long(sup-inf+1)*(palabras+1));
            for (long w=sup-inf;w>=0;--w) {
                auto q=v.begin()+w*palabras;
                if (w) copy_backward(q,q+palabras,q+palabras+w);
                v[w*(palabras+1)+palabras]=0;
            }
        }
        ++palabras;
    }
    void iniciar(const Datos &p) {
        assert(j==p.h && palabras==1);
        for (int c=0;c<int(tabla.size());++c) {
            for (int w=p.umbral[c][j];w<=sup;++w) *dato(c,w)=1;
            for (int r=0;r<=12;++r) lado[c][r]=int(j-r>=p.umbral[c][j]);
        }
    }
    void atras(const Datos &p,Capa &sig) {
        assert(sig.j==j+1);
        if (sig.palabras!=palabras) sig.ampliar();
        assert(sig.palabras==palabras);
        const int alto=min(j,p.fin);
        mpz_class media=mpz_class(1)<<(p.h-j);
        for (int c=0;c<int(tabla.size());++c) {
            const int a=p.par[c], b=p.impar[c], piso=p.umbral[c][j];
            assert(p.bajo[j]<=piso && piso<=alto);
            // La fila tiene una celda nula antes del primer peso y una de saturación al final.
            const long n=long(alto-piso+1)*palabras;
            auto lleva=mpn_add_n(dato(c,piso),sig.dato(a,piso),sig.dato(b,piso+1),n);
            assert(!lleva);
            if (sup>alto) copy_n(dato(c,alto),palabras,dato(c,alto+1));
            const bool uno=p.restos[c]%3==1;
            for (int r=0;r<=(uno ? 12:11);++r) {
                int w=j-r;
                if (w<piso) continue;
                auto &u=lado[c][r];
                if (w>=p.fin) u=media;
                else if (uno) {
                    sig.poner(u,b,w+1);
                    u*=2;
                } else {
                    assert(p.restos[a]%3==1 && p.restos[b]%3==2);
                    u=sig.lado[a][r+1]+sig.lado[b][r];
                }
            }
        }
    }
    // En un corte intermedio ya está resuelta la condición de lado
    // del prefijo que se estudia. Se cuentan palabras, sin duplicar.
    // Para la clase con una racha de unos y luego 00 después del paso 42.
    void precio_seis(const Datos &p,ostream &archivo) {
        if (j<45) return;
        const int iniciales[]={380,479,263,668};
        const int y=j>=49?182:iniciales[j-45], w=j-16, c=p.indice[y];
        assert(p.d==6 && c>=0 && w>=p.umbral[c][j]);
        mpz_class total;
        if (w>=p.fin) total=mpz_class(1)<<(p.h-j);
        else poner(total,c,w);
        archivo<<j<<','<<w<<','<<y<<','<<total<<'\n';
    }
    void sufijos(const Datos &p) {
        ofstream archivo("sufijos-"+to_string(p.h)+"-"+to_string(p.d)+"-"+to_string(j)+".csv");
        archivo.exceptions(ios::badbit|ios::failbit);
        archivo<<"H,D,j,w,c,terminaciones\n";
        for (int c=0;c<int(tabla.size());++c) for (int w=p.bajo[j];w<=j;++w) {
            mpz_class total;
            if (w>=p.fin) total=mpz_class(1)<<(p.h-j);
            else if (w>=p.umbral[c][j]) poner(total,c,w);
            archivo<<p.h<<','<<p.d<<','<<j<<','<<w<<','<<p.restos[c]<<','<<total<<'\n';
        }
        archivo.close();
    }
    void salida(const Datos &p) {
        cout<<"H,D,w,c,doble,izquierda\n";
        for (int c=0;c<int(tabla.size());++c) for (int w=19;w<=25;++w) {
            mpz_class total;
            if (w>=p.fin) total=mpz_class(1)<<(p.h-j+1);
            else if (w>=p.umbral[c][j]) {
                poner(total,c,w);
                total*=2;
            }
            auto &u=lado[c][j-w];
            assert(0<=u && u<=total);
            cout<<p.h<<','<<p.d<<','<<w<<','<<p.restos[c]<<','<<total<<','<<u<<'\n';
        }
    }
};

int main(int argc,char** argv) {
    if (argc<3) return 2;
    Datos p(stoi(argv[1]),stoi(argv[2]));
    vector<bool> cortes(p.h+1,false);
    ofstream serie;
    for (int i=3;i<argc;++i) {
        if (string(argv[i])=="serie6") {
            if (p.h<45 || p.d!=6) return 2;
            serie.open("serie6-"+to_string(p.h)+".csv");
            serie.exceptions(ios::badbit|ios::failbit);
            serie<<"j,w,c,terminaciones\n";
            continue;
        }
        int j=stoi(argv[i]);
        if (j<30 || j>=p.h) return 2;
        cortes[j]=true;
    }
    Capa f(p,p.h);
    f.iniciar(p);
    if (serie.is_open()) f.precio_seis(p,serie);
    for (int j=p.h-1;j>=30;--j) {
        Capa g(p,j);
        g.atras(p,f);
        f=move(g);
        if (cortes[j]) f.sufijos(p);
        if (serie.is_open()) f.precio_seis(p,serie);
        if (p.h>=4000 && j%1024==0) cerr<<p.d<<' '<<j<<'\n';
    }
    if (serie.is_open()) serie.close();
    f.salida(p);
}
