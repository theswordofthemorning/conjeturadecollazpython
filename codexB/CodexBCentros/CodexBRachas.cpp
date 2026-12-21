// Codex B. Comprobación alternativa de los centros de W+h+16.
// Ventana desde Z, descensos por rachas y reloj situado en cada potencia.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <vector>

namespace CodexBRachas {
using namespace std;
using Z=mpz_class;
using U=unsigned long;
constexpr int nmax=1024;
vector<Z> potencia;
U cortas[41];
struct Fila {
    string tipo;
    long id;
    int b;
    Z codigo,x;
    int j;
    Z z;
    int w;
};

void preparar() {
    potencia.emplace_back(1);
    for(int i=1;i<=nmax;++i)potencia.push_back(3*potencia.back());
    for(int i=0;i<=40;++i)cortas[i]=potencia[i].get_ui();
}

struct Relojes {
    int tope[nmax+1];
    explicit Relojes(int s) {
        // 2^(i-s) <= 3^(v-16). Avanza el mayor i aceptable por peso.
        int i=-1;
        Z r=Z(1)<<s;
        for(int v=0;v<=nmax;++v) {
            while((potencia[16]<<(i+1))<=r)++i;
            tope[v]=i;
            r*=3;
        }
    }
};

// Sólo se usan los primeros 54 bits de la ruta para la criba inicial.
// En enteros sin signo, el producto se puede truncar a los bits conservados.
bool comienzo(U a,const Relojes &r) {
    int i=0,v=0;
    while(i<54) {
        if(a&1) {
            ++a;
            if(a==0)return true;
            int f=min(54-i,__builtin_ctzl(a));
            if(f>40)return true;
            a=(a>>f)*cortas[f]-1;
            v+=f;
            i+=f;
        } else {
            if(!a)return true;
            int f=min(54-i,__builtin_ctzl(a));
            a>>=f;
            i+=f;
            if(i>r.tope[v])return false;
        }
    }
    return true;
}

bool aceptar(Z y,int d,int p,const Z &z,const Relojes &r) {
    int w=0,i=0;
    while(i<d) {
        bool bit=mpz_odd_p(y.get_mpz_t());
        if(bit)++y;
        int k=min(d-i,static_cast<int>(mpz_scan1(y.get_mpz_t(),0)));
        assert(k>0);
        y>>=k;
        if(bit) {
            y*=potencia[k];
            --y;
            w+=k;
        }
        i+=k;
        if(i>r.tope[w])return false;
    }
    if(w<p)return false;
    int h=w-p;
    Z alto=potencia[h]*(z+1);
    return y<alto&&y+(Z(1)<<h)>=alto;
}

int resolver(const Fila &f,int s,const Relojes &r) {
    // El término aditivo de cada impar es <= lambda/3.
    int d=f.j+s;
    int p=f.w+16;
    Z bajo=(f.z<<d)/potencia[p]-((Z(d)<<s)+potencia[17]-1)/potencia[17];
    if(bajo<1)bajo=1;
    Z alto=(((f.z+1)<<d)-1)/potencia[p];
    if(mpz_even_p(bajo.get_mpz_t()))++bajo;
    assert(d>=54&&d<=nmax&&p<=d);
    int n=0;
    if(alto<bajo)return n;
    Z largo=alto-bajo;
    assert(largo<100000000);
    U a=bajo.get_ui(), b=largo.get_ui();
    for(U k=0;k<=b;k+=2) {
        if(comienzo(a+k,r)&&aceptar(bajo+k,d,p,f.z,r))++n;
    }
    return n;
}
}

int main(int argc,char** argv) {
    using namespace CodexBRachas;
    assert(argc==4&&sizeof(U)==8);
    const int hilos=stoi(argv[1]),n=stoi(argv[2]);
    assert(hilos>=1&&hilos<=10&&n>=1&&n<=16);
    preparar();
    vector<Fila> filas;
    ifstream archivo(argv[3]);
    Fila f;
    while(archivo>>f.tipo>>f.id>>f.b>>f.codigo>>f.x>>f.j>>f.z>>f.w) {
        assert(f.b==14&&f.x>0&&f.z>0&&f.w>0&&f.w<=f.j&&f.j<=850);
        Z z=f.x;
        int w=0;
        for(int i=0;i<f.j;++i) {
            if(mpz_odd_p(z.get_mpz_t())) {z=3*z+1; ++w;}
            z>>=1;
        }
        assert(f.w==w&&f.z==z&&potencia[w]>(Z(1)<<f.j));
        filas.push_back(f);
    }
    assert(archivo.eof()&&!filas.empty());
    assert((Z(1)<<25)<potencia[16]&&potencia[16]<(Z(1)<<26));
    vector<Relojes> relojes;
    for(int k=0;k<n;++k)relojes.emplace_back(26+k);
    vector<vector<int>> cantidades(filas.size(),vector<int>(n));
    #pragma omp parallel for schedule(dynamic,4) num_threads(hilos)
    for(int i=0;i<int(filas.size());++i)
        for(int k=0;k<n;++k)cantidades[i][k]=resolver(filas[i],26+k,relojes[k]);
    cout<<"tipo,id,b,nodo,j,w,s0";
    for(int i=0;i<n;++i)cout<<",a"<<i;
    cout<<'\n';
    for(size_t i=0;i<filas.size();++i) {
        auto &v=filas[i];
        cout<<v.tipo<<','<<v.id<<','<<v.b<<','<<v.codigo<<','<<v.j<<','<<v.w<<",26";
        for(int a:cantidades[i])cout<<','<<a;
        cout<<'\n';
    }
}
