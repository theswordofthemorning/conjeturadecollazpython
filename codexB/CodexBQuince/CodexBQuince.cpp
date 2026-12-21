// Codex B. Dos tritos de reserva por encima de la base.
// Se mira hasta el segundo paso impar, con la coordenada normalizada.
// Los contadores son exactos y se almacenan en base 2^64.
#include "CodexBLectura.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
#include <numeric>
#include <omp.h>
using namespace std;

namespace {
using U = uint64_t;
using A = __uint128_t;
constexpr int H=389, W=258, P=7863, Q=4961;
int kmax, tope, K[W+6], tres[19], dos[H+5], mitad[H+5];
constexpr int piso(int j) {return j*Q/P;}
constexpr int coord(int z) {return z-z/3-1;}
constexpr int centro(int i) {return i+i/2+1;}
constexpr int fuerza(int j,int w) {return w*P-j*Q;}

struct Cortes {
    int directo, uno, bajo, alto;
    int regla(int s) const {
        return (s<directo) | ((s<uno)<<1) | ((s<bajo)<<2) | ((s<alto)<<3);
    }
};
vector<Cortes> corte[17];
vector<int> sensibles[16], ultimos;

void construir(int k,int inicio,int hilos) {
    assert((k==14||k==15) && inicio==13);
    kmax=k;
    tope=inicio;
    tres[0]=1;
    for(int d=1;d<19;d++) tres[d]=3*tres[d-1];
    for(int w=0;w<=W+5;w++) K[w]=(w>=256?1:min(k,max(10,w-58)));
    dos[0]=mitad[0]=1;
    for(int j=1;j<H+5;j++) {
        dos[j]=2*dos[j-1]%tres[k];
        int a=mitad[j-1];
        mitad[j]=(a+(a%2)*tres[k])/2;
    }
    assert(fuerza(H+3,256)>P+(k+1)*(P-Q));
    vector<int> g(1);
    for(int d=0;d<=k;d++) {
        int M=tres[d];
        vector<int> v(3*M);
        int mejoras=0;
        // Clasificar por el primer paso impar de la inversión.
        #pragma omp parallel for num_threads(hilos) reduction(+:mejoras)
        for(int z=1;z<3*M;z++) if(z%3) {
            int j0=(z%3==2 ? 1:2);
            int t=0;
            for(int j=j0; j*Q < (d+1)*P; j+=2) {
                U antes=((U(z)<<j)-1)/3;
                t=max(t,P-j*Q+g[antes%M]);
            }
            v[z]=t;
            assert(t>=g[z%M]);
            mejoras+=t>g[z%M];
        }
        if(d==1 || d>=10) {
            cerr<<"impares "<<d+1<<" mejoras "<<mejoras<<'\n';
            auto &u=corte[d];
            u.resize(M);
            for(int z=1;z<M;z++) if(z%3) {
                int y=(z-1+(1-z%2)*M)/2;
                u[z]={g[z], v[3*z+1]-P, g[y]+Q, v[3*z+2]-P};
            }
        }
        g.swap(v);
    }
    auto difiere=[](Cortes a,Cortes b) {
        return a.directo!=b.directo || a.uno!=b.uno || a.bajo!=b.bajo || a.alto!=b.alto;
    };
    for(int t=tope+1;t<=kmax;t++) {
        int m=tres[tope];
        for(int z=1;z<m;++z) if(z%3)
            for(int y=z+m;y<tres[t];y+=m)if(difiere(corte[t][z],corte[t][y])) {
                sensibles[t].push_back(z);
                break;
            }
        cerr<<"candidatos "<<t<<" "<<sensibles[t].size()<<'\n';
    }
    if(kmax==15) {
        int m=tres[14];
        for(int z=1;z<m;++z)if(z%3) {
            if(difiere(corte[15][z],corte[15][z+m]) ||
               difiere(corte[15][z],corte[15][z+2*m])) ultimos.push_back(z);
        }
        cerr<<"último trito "<<ultimos.size()<<'\n';
    }
}

// Para los pesos a los que llegan dos tritos extras, un impar
// puede trasladar el primero a la posición del último en el hijo.
// Se marcan exactamente las preimágenes de un contraste de umbral.
void marcar(int w,vector<int>& mapa) {
    int k=K[w],m=tres[tope];
    auto inferior=[](int u){return max(u,(P*u-P-(K[u]+1)*(P-Q))/Q);};
    auto superior=[](int u){return min(H+3,(P*u-1)/Q);};
    const auto &c=corte[k];
    for(int j=inferior(w);j<=superior(w);j++) {
        int s=fuerza(j,w),a=dos[j];
        for(int z:sensibles[k]) {
            int g=c[z].regla(s);
            for(int h=z+m;h<tres[k];h+=m)if(g!=c[h].regla(s)) {
                mapa[coord(int(U(a)*z%m))]=3;
                break;
            }
        }
    }
    if(k==15)for(int j=inferior(w);j<=superior(w);j++) {
        int s=fuerza(j,w);
        for(int z:ultimos) {
            int g=c[z].regla(s);
            if(c[z+3*m].regla(s)!=g || c[z+6*m].regla(s)!=g) {
                mapa[coord(int(U(dos[j])*z%m))]=9;
            }
        }
    }
    if(K[w+1]!=15)return;
    const auto& u=corte[15];
    for(int i=inferior(w+1);i<=superior(w+1);i++) {
        int s=fuerza(i,w+1);
        for(int z:ultimos) {
            int g=u[z].regla(s);
            if(u[z+3*m].regla(s)==g && u[z+6*m].regla(s)==g)continue;
            int a=int(U(dos[i])*z%(3*m));
            int inicio=w+(dos[w]%3!=a%3);
            for(int j=inicio;j<i;j+=2) {
                int delta=a-dos[j]%(3*m);
                if(delta<0)delta+=3*m;
                if(delta%9==0)continue;
                int t=coord(delta/3);
                mapa[t]=max(mapa[t],3);
            }
        }
    }
}

struct Fila {
    int k,m,n,l,alto;
    vector<int> donde;
    vector<U> valor;
    void reservar(int w) {
        k=K[w];m=tres[min(k,tope)];n=2*(m/3);l=(H-w)/64+1;
        alto=tres[k];
        donde.assign(n+1,1);
        if(k>tope)marcar(w,donde);
        int d=0;
        for(int i=0;i<=n;i++) {
            int a=donde[i];
            donde[i]=d;
            d+=a;
        }
#ifndef SOLO_MEMORIA
        valor.assign(size_t(donde[n])*3*l,0);
#endif
    }
    U *celdas(int posicion) {
        return valor.data()+posicion*3*l;
    }
    void soltar(){
        vector<int>().swap(donde);
        vector<U>().swap(valor);
        n=0;
    }
};
Fila filas[W+1];

bool finaliza(int j,int w,int z,int f) {
    int s=fuerza(j,w);
    if(s<=0 || f==3) return false;
    int r=corte[K[w]][z].regla(s);
    if(r&1) return false;
    if(j==H+3) return true;
    f |= (s<=P);
    if(f==3) return false;
    for(int bit=0;bit<2;bit++) {
        if((!bit && s<=Q) || (bit && (r&2))) continue;
        if(z%3==1 && (f & (1<<bit))) continue;
        int a=z%3==1?0:f;
        if(bit) a |= (r>>2);
        int m=tres[K[w+bit]], u=(bit?3*z+1:z);
        int y=((u+(u%2)*m)/2)%m;
        if(finaliza(j+1,w+bit,y,a)) return true;
    }
    return false;
}

void inicial(int hilos) {
    for(int w=piso(H)+1;w<=W;w++) {
        auto &f=filas[w];
        f.reservar(w);
        #pragma omp parallel for num_threads(hilos)
        for(int i=0;i<f.n;i++) {
            int base=f.donde[i];
            int t=f.donde[i+1]-base;
            for(int b=0;b<f.alto/f.m;b++) {
                int z=int(U(centro(i)+b*f.m)*mitad[H]%f.alto);
                U *p=f.celdas(base+(b%t));
                for(int aviso=0;aviso<3;aviso++) {
                    bool acepta=finaliza(H,w,z,aviso);
                    if(b>=t) assert(p[f.l*aviso]==acepta);
                    p[f.l*aviso]=acepta;
                }
            }
        }
    }
}

inline void sumar(U *p,const U *a,const U *b,int l,int h) {
    A c=0;
    for(int i=0;i<h;i++) {
        c+=A(a[i])+b[i];
        p[i]=U(c); c>>=64;
    }
    if(h<l) {c+=a[h];p[h]=U(c);c>>=64;}
    assert(c==0);
}

template<bool libre>
void etapa(int j,int w,Fila &f,Fila &s) {
    const int l=f.l,d=s.l,L=min(l,(H-j)/64+1),D=min(L,d);
    const int S=fuerza(j,w),r0=coord(dos[j]%s.alto);
    const auto &u=corte[f.k];
    const int factor=mitad[j];
    const U nada[6]={};
    #pragma omp for schedule(static)
    for(int i=0;i<f.n;i++) {
        bool consume=(i%2==j%2);
        int q=centro(i);
        int r=(s.n==2?r0:r0+2*q);
        int b=0;
        while(r>=s.n) {r-=s.n;b++;}
        assert(r>=0&&r<s.n);
        int base=s.donde[r];
        int opciones=s.donde[r+1]-base;
        for(int a=f.donde[i], h=0;a<f.donde[i+1];a++,h++) {
            int var=opciones==1?0:(b+3*h)%opciones;
            const U *y=s.celdas(base+var);
            U *x=f.celdas(a);
            if(libre) {
                if(consume) {
                    for(int p=0;p<L;p++) {
                        x[2*l+p]=x[p];
                        x[l+p]=p<D?y[p]:0;
                    }
                    sumar(x,x,y,L,D);
                } else {
                    for(int t=0;t<3;t++) sumar(x+t*l,x+t*l,y+t*d,L,D);
                }
                continue;
            }
            int z=int(U(q+h*f.m)*factor%f.alto);
            int regla=u[z].regla(S);
            U aux[18];
            for(int t=0;t<3;t++) {
                int m=t|int(S<=P), tras=consume?0:m;
                bool par=!(regla&1) && m!=3 && S>Q && (!consume||!(m&1));
                int siguiente=tras|(regla>>2);
                bool impar=!(regla&3) && m!=3 && siguiente!=3 && (!consume||!(m&2));
                sumar(aux+t*l,par?x+tras*l:nada,impar?y+siguiente*d:nada,L,D);
            }
            for(int t=0;t<3;t++)copy_n(aux+t*l,L,x+t*l);
        }
    }
}

void retrocede(int j,int hilos) {
    if(j+2<=W)filas[j+2].soltar();
    int a=piso(j)+1,b=min(j,W);
    if(!filas[a].n)filas[a].reservar(a);
    Fila otra;
    if(b==W)otra=filas[b];
    #pragma omp parallel num_threads(hilos)
    for(int w=a;w<=b;++w) {
        auto &f=filas[w],&s=w==W?otra:filas[w+1];
        if(fuerza(j,w)>P+(f.k+1)*(P-Q))etapa<true>(j,w,f,s);
        else etapa<false>(j,w,f,s);
    }
}

string consulta(int j,int w,int z,int estado) {
    auto &f=filas[w];
    assert(f.n && z%3);
    int a=estado/2;
    assert(!a || (a<=2)==(z%3==2));
    int aviso=(estado&1) | (a?1+(a-1)%2:0);
    if(aviso==3)return "0";
    int q=int(U(dos[j])*z%f.alto);
    int i=coord(q%f.m);
    int pos=f.donde[i]+(q/f.m)%(f.donde[i+1]-f.donde[i]);
    const U* p=f.celdas(pos)+aviso*f.l;
    string t="0";
    for(int m=64*f.l-1;m>=0;--m) {
        int b=(p[m/64]>>(m%64))&1;
        for(char &k:t) {b+=2*(k-'0');k='0'+b%10;b/=10;}
        if(b)t+=char('0'+b);
    }
    reverse(t.begin(),t.end());
    return t;
}

void escribir(ofstream &out,int j,int a,int b) {
    for(int w=a;w<=b;w++) {
        auto &f=filas[w];
        assert(f.k<=tope);
        for(int z=1;z<f.m;z++)if(z%3) {
            int i=coord(int(U(dos[j])*z%f.m));
            auto *t=f.celdas(f.donde[i]);
            for(int g=0;g<3;g++) {
                array<U,6> v{};
                copy_n(t+g*f.l,f.l,v.data());
                out.write(reinterpret_cast<const char*>(v.data()),48);
            }
        }
    }
    assert(out);
}
}

#ifdef SOLO_MEMORIA
int main(){
    double inicio=omp_get_wtime();
    construir(15,13,3);
    array<size_t,W+1> cargas{};
    for(int w=43;w<=W;w++){
        Fila f;
        f.reservar(w);
        int suma=f.donde[f.n];
        cargas[w]=size_t(suma)*24*f.l+4*f.donde.size();
        if(w>71 && w<256)cout<<w<<' '<<suma<<' '<<f.n<<' '<<cargas[w]<<'\n';
    }
    size_t maximo=0;int fase=0;
    for(int j=H;j>=68;j--){
        size_t v=0;
        for(int w=piso(j)+1;w<=min(j,W);w++)v+=cargas[w];
        if(v>maximo){maximo=v;fase=j;}
    }
    cerr<<"máximo MB "<<maximo/1000000<<" fecha "<<fase<<" segundos "<<omp_get_wtime()-inicio<<"\n";
}
#else
int main(int argc,char **argv) {
    assert(argc==6 || argc==7);
    Consultas preguntas;
    if(argc==7)preguntas.abrir(argv[6]);
    const int k=stoi(argv[1]),base=stoi(argv[2]),hilos=stoi(argv[3]);
    assert(hilos>=1 && hilos<=10 && k>=14 && k<=15 && base==13);
    unsigned x=1;
    assert(*reinterpret_cast<unsigned char*>(&x)==1);
    ofstream f(argv[4],ios::binary),a(argv[5],ios::binary);
    assert(f&&a);
    double inicio=omp_get_wtime();
    construir(k,base,hilos);
    inicial(hilos);
    preguntas.escribir(H,consulta);
    for(int j=H-1;j>=68;j--) {
        retrocede(j,hilos);
        preguntas.escribir(j,consulta);
        if(j%20==0) {
            size_t celdas=0,extra=0,bytes=0;
            for(auto &t:filas)if(t.n) {
                celdas+=t.n;extra+=t.donde[t.n]-t.n;
                bytes+=t.valor.size()*8+t.donde.size()*4;
            }
            cerr<<"fecha "<<j<<" base "<<celdas<<" adicionales "<<extra<<" MB "<<bytes/1000000
                <<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
        }
        if(j>=69&&j<=108)escribir(f,j,69,69);
        if(j==68)escribir(a,j,43,68);
    }
    f.close();a.close();
    assert(f&&a);
}
#endif
