// Barrido ascendente, desde los cinco padres de peso 16 hasta la fecha
// elegida. Las ganancias vienen de una enumeración de palabras inversas.
// Cada contador es un entero en base 2^32.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>

using namespace std;
using N=uint64_t;
using U=uint32_t;
struct Par {int p,l;};
struct Ganancias {Par directa,uno,dos;};
struct Tabla {
    int k,M=1;
    int limite[431];
    int vecinos[92][2];
    vector<Ganancias> g;
    void cargar(const char* ruta) {
        cin>>k;
        assert(1<=k && k<=10);
        for (int i=0;i<k;++i) M*=3;
        for (int j=0;j<=390;++j) cin>>limite[j];
        for (int j=391;j<=430;++j) limite[j]=4961*j/7863;
        g.resize(M);
        for (auto& fila:g) {
            for (auto b:{&fila.directa,&fila.uno,&fila.dos}) {
                cin>>b->p>>b->l;
                assert(cin && b->p<=k+1 && b->l<=17);
            }
        }
        ifstream datos(ruta);
        int n;
        datos>>n;
        assert(n==92);
        for (auto& hijos:vecinos) {
            int p,q,d;
            datos>>p>>q>>d>>hijos[0]>>hijos[1];
            assert(datos && hijos[0]>=0 && hijos[1]>=0 && hijos[0]<92 && hijos[1]<92);
        }
    }
    int umbral(Par b,int j) const {
        if (j>b.l) return limite[j-b.l]+b.p;
        return b.p-limite[b.l-j]-1;
    }
    int paso(int z,int p) const {
        int a=p ? 3*z+1 : z;
        return ((a%2 ? a+M : a)/2)%M;
    }
    // El índice 0 está libre, 1 y 2 prohíben 00 y 01 tras una racha
    // de unos, 3 y 4 prohíben el siguiente cero o uno.
    int sucesor(int j,int w,int z,int dato,int bit) const {
        const auto& a=g[z];
        if (w<=umbral(a.directa,j)) return -1;
        int estado=dato/2;
        bool signo=dato%2 || w<=limite[j]+1;
        if (signo && z%3==1 && bit==0) return -1;
        int nuevo=signo && z%3==2;
        if (!bit) {
            if (estado==3 || w<=limite[j+1]) return -1;
            if (estado==1 || estado==2) nuevo+=2*(estado+2);
        } else {
            if (estado==4 || w+1<=umbral(a.uno,j)) return -1;
            int m=z%2 ? (z-1)/2 : (z+M-1)/2;
            bool izquierda=estado==1 || w<=umbral(g[m].directa,j+1);
            bool derecha=estado==2 || w+1<=umbral(a.dos,j);
            if (izquierda && derecha) return -1;
            if (izquierda) nuevo+=2;
            if (derecha) nuevo+=4;
        }
        return nuevo;
    }
};

struct Lista {
    int w,z,f,n;
    N v;
    bool operator<(const Lista& a) const {
        if (n!=a.n) return n<a.n;
        if (z!=a.z) return z<a.z;
        if (w!=a.w) return w<a.w;
        return f<a.f;
    }
};

vector<Lista> tramos(const Tabla& T,int J,vector<Lista> capa,int desde,bool soltar=true) {
    for (int j=desde;j<J;++j) {
        vector<Lista> destinos;
        destinos.reserve(capa.size()*2);
        for (auto [w,z,f,n,v]:capa) {
            for (int b:{0,1}) {
                int siguiente=T.vecinos[n][b];
                if (siguiente==1) continue;
                int i=T.sucesor(j,w,z,f,b);
                if (i<0) continue;
                destinos.push_back({w+b,T.paso(z,b),i,soltar && j+1==J ? 0 : siguiente,v});
            }
        }
        sort(destinos.begin(),destinos.end());
        capa.clear();
        for (auto& e:destinos) {
            if (capa.empty() || capa.back()<e) capa.push_back(e);
            else capa.back().v+=e.v;
        }
    }
    return capa;
}

vector<Lista> inicio(const Tabla& T,int J) {
    return tramos(T,J,{{16,T.M-1,0,2,1}},16);
}

struct Contador {
    array<U,12> digitos{};
    void sumar(const Contador& b,int n) {
        N acarreo=0;
        for (int i=0;i<n;++i) {
            acarreo+=N(digitos[i])+b.digitos[i];
            digitos[i]=U(acarreo);
            acarreo>>=32;
        }
        assert(!acarreo);
    }
    string decimal() const {
        string r="0";
        for (int i=11;i>=0;--i) {
            N u=digitos[i];
            for (char& c:r) {
                u+=N(c-'0')<<32;
                c=char('0'+u%10);
                u/=10;
            }
            while (u) {
                r.push_back(char('0'+u%10));
                u/=10;
            }
        }
        reverse(r.begin(),r.end());
        return r;
    }
};

struct Sitio {
    Contador por_estado[10];
    unsigned activos=0;
    void agregar(int e,const Contador& valor,int n) {
        if (activos&(1u<<e)) por_estado[e].sumar(valor,n);
        else {
            activos|=1u<<e;
            por_estado[e]=valor;
        }
    }
};
using Fila=vector<Sitio>;
int iresto(int z) { return z/3*2+z%3-1; }

#ifndef ALTURA_COMO_BIBLIOTECA
int main(int argc,char** argv) {
    assert(argc==5);
    Tabla T;
    T.cargar(argv[1]);
    int J=stoi(argv[2]),H=stoi(argv[3]),hilos=stoi(argv[4]);
    assert(17<=J && J<=68 && J<=H && H<=389 && 1<=hilos && hilos<=12);
    int ancho=T.M/3*2;
    int techo=T.limite[H+1]+T.k+2;
    vector<Fila> capa(techo+1),sig(techo+1);
    auto filas=inicio(T,J);
    N entradas=0;
    for (int w=T.limite[J]+1;w<=min(techo,J);++w) capa[w].resize(ancho);
    for (auto [w,z,f,n,v]:filas) {
        assert(n==0);
        entradas+=v;
        Contador c;
        c.digitos[0]=U(v);
        c.digitos[1]=U(v>>32);
        capa[min(w,techo)][iresto(z)].agregar(f,c,2);
    }
    cout<<T.k<<','<<J<<','<<H<<','<<filas.size()<<','<<entradas<<flush;
    vector<Lista>().swap(filas);
    for (int j=J;j<H;++j) {
        int bajo=T.limite[j]+1,alto=min(j,techo);
        int menor=T.limite[j+1]+1,mayor=min(j+1,techo);
        int n=(j+1-16)/32+1;
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for (int w=menor;w<=mayor;++w) {
            if (sig[w].empty()) sig[w].resize(ancho);
            else for (auto& v:sig[w]) v.activos=0;
        }
        // En cada pase los pares de pesos de salida son disjuntos.
        for (int i=0;i<2;++i) {
            #pragma omp parallel for num_threads(hilos) schedule(dynamic)
            for (int w=bajo+i;w<=alto;w+=2) {
                for (int u=0;u<ancho;++u) {
                    const auto& actual=capa[w][u];
                    int z=(u/2)*3+1+u%2;
                    unsigned pendientes=actual.activos;
                    while (pendientes) {
                        int f=__builtin_ctz(pendientes);
                        pendientes&=pendientes-1;
                        for (int paridad=0;paridad<2;++paridad) {
                            int s=T.sucesor(j,w,z,f,paridad);
                            if (s<0) continue;
                            int r=iresto(T.paso(z,paridad));
                            sig[min(techo,w+paridad)][r].agregar(s,actual.por_estado[f],n);
                        }
                    }
                }
            }
        }
        if (menor>bajo) {
            Fila().swap(capa[bajo]);
            Fila().swap(sig[bajo]);
        }
        capa.swap(sig);
    }
    Contador total;
    for (int w=T.limite[H]+1;w<=min(techo,H);++w) {
        for (int z=1;z<T.M;++z) if (z%3 && w>T.umbral(T.g[z].directa,H)) {
            const auto& s=capa[w][iresto(z)];
            for (int v=0;v<10;++v)
                if (s.activos&(1u<<v)) total.sumar(s.por_estado[v],12);
        }
    }
    cout<<','<<total.decimal()<<'\n';
}
#endif
