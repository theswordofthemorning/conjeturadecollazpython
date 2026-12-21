// Contar prolongaciones conservando sólo el signo pendiente.
// Coordenada de la fila de peso w en la fecha j: u = 2^j z mod 3^k.
// Los pasos pares no cambian u. El impar suma 2^j tras triplicarlo.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>

namespace {
using namespace std;
using N=std::uint64_t;
using Ancho=__uint128_t;

constexpr int T=389, ALTO=258, GRANDE=7863, CHICO=4961;
constexpr int cifra(int j,int w) {return GRANDE*w-CHICO*j;}
constexpr int piso(int j) {return CHICO*j/GRANDE;}
constexpr int orden(int z) {return z-z/3-1;}
constexpr int valor(int i) {return i+i/2+1;}
int tres[17],nivel[ALTO+5],dos[T+5],inverso[T+5],maximo;

struct Umbrales {
    int directo,extra,izquierdo,derecho;
    int prohibido(int s) const {return (s<izquierdo)+2*(s<derecho);}
};
vector<Umbrales> controles[16];
vector<int> avanzar(const vector<int>& anterior) {
    int M=anterior.size();
    vector<int> v(M*3);
    for(int z=1;z<3*M;++z)if(z%3) {
        // Hasta el primer impar inverso se duplica 0,1,2,... veces.
        N x=z;
        for(int i=1;i*CHICO<int(GRANDE*16);++i) {
            if(x%3==2) v[z]=max(v[z],GRANDE-CHICO*i+anterior[(2*x-1)/3%M]);
            x*=2;
        }
    }
    return v;
}
void iniciar(int k) {
    assert(10<=k && k<=13);
    maximo=k;
    tres[0]=1;
    for(int i=1;i<=16;++i)tres[i]=3*tres[i-1];
#ifdef PISO_SIGNO
    // Las cifras que desconocemos se completan a favor del inversor.
    assert(k==11);
    vector<int> a(1,(16-k)*(GRANDE-CHICO));
#else
    vector<int> a(1);
#endif
    for(int i=0;i<=k;++i) {
        auto b=avanzar(a);
        if(i==1 || i>=10) {
            int m=tres[i];
            controles[i].resize(m);
            for(int z=1;z<m;++z)if(z%3) {
                int y=(z-1+(z%2?0:m))/2;
                controles[i][z]={a[z],b[3*z+1]-GRANDE,a[y]+CHICO,b[3*z+2]-GRANDE};
            }
        }
        a.swap(b);
    }
#ifdef PISO_SIGNO
    for(int w=0;w<=ALTO+4;++w)nivel[w]=w>=256?1:k;
    assert(cifra(392,256)>68000);
#else
    for(int w=0;w<=ALTO+4;++w) nivel[w]=w>=256?1:min(k,max(10,w-58));
#endif
    assert(cifra(392,256)>2*GRANDE+(k+1)*(GRANDE-CHICO));
    dos[0]=inverso[0]=1;
    for(int i=1;i<=T+4;++i) {
        dos[i]=2*dos[i-1]%tres[k];
        int h=inverso[i-1];
        inverso[i]=(h+(h%2)*tres[k])/2;
    }
}

struct Fila {
    int k=0,m=0,n=0,l=0;
    vector<N> almacen;
    void crear(int w) {
        k=nivel[w]; m=tres[k]; n=m/3*2; l=(T-w)/64+1;
        almacen.assign(n*3*l,0);
    }
    N* sitio(int i,int f=0) {return almacen.data()+l*(i*3+f);}
    void soltar(){vector<N>().swap(almacen);}
};
Fila filas[ALTO+1];

#ifdef PISO_SIGNO
bool alcanza(int j,int w,int z,int f) {
    int s=cifra(j,w),k=nivel[w],m=tres[k];
    // Sólo se construye una cola. Un cero inicial si nos lo exige
    // el signo y luego tantos unos como sean precisos hasta el margen.
    while(s<=68000) {
        auto u=controles[k][z];
        if(s<=0 || s<u.directo)return false;
        f|=int(s<=GRANDE);
        if(f==3)return false;
        bool uno=z%3==1;
        bool impar=!(uno && f==2);
        if(uno)f=0;
        if(impar) {
            f|=u.prohibido(s);
            if(f==3 || s<u.extra)return false;
            z=3*z+1;
            s+=GRANDE;
        }
        s-=CHICO;
        z=((z+z%2*m)/2)%m;
    }
    return true;
}
#else
bool alcanza(int j,int w,int z,int f) {
    if(f==3)return false;
    int k=nivel[w],s=cifra(j,w);
    auto u=controles[k][z];
    if(s<u.directo)return false;
    if(j==T+3)return true;
    f|=int(s<=GRANDE);
    if(f==3)return false;
    int uno=z%3==1;
    auto paso=[&](int a,int b,int aviso) {
        int m=tres[nivel[w+b]];
        int t=(a+(a%2)*m)/2;
        return alcanza(j+1,w+b,t%m,aviso);
    };
    int pasa=uno?0:f;
    if(s>CHICO&&(!uno||!(f&1))&&paso(z,0,pasa))return true;
    return s>=u.extra&&(!uno||!(f&2))&&paso(3*z+1,1,pasa|u.prohibido(s));
}
#endif
void inicio(int hilos) {
    for(int w=piso(T)+1;w<=ALTO;++w) {
        auto& fila=filas[w];
        fila.crear(w);
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for(int i=0;i<fila.n;++i) {
            int z=int(N(valor(i))*inverso[T]%fila.m);
            for(int f=0;f<3;++f) *fila.sitio(i,f)=alcanza(T,w,z,f);
        }
    }
}

inline void sumar(N* r,const N* a,const N* b,int n,int h) {
    Ancho c=0;
    for(int i=0;i<h;++i) {
        c+=Ancho(a[i])+b[i];
        r[i]=N(c);
        c>>=64;
    }
    if(h<n) {c+=a[h];r[h]=N(c);c>>=64;}
    assert(!c);
}

template<bool libre>
void retroceder(int j,int w,Fila& origen,Fila& impar) {
    int s=cifra(j,w);
    int l=origen.l,t=impar.l;
    int n=min(l,(T-j)/64+1),h=min(n,t);
    int p=dos[j]%impar.m,index0=orden(p);
    auto& tabla=controles[origen.k];
    int u=inverso[j];
    N vacio[6]={};
    #pragma omp for schedule(static)
    for(int i=0;i<origen.n;++i) {
        bool primer=(i%2==j%2);
        int r=valor(i);
        int b=impar.n==2?index0:2*r+index0;
        if(b>=impar.n)b-=impar.n;
        if(b>=impar.n)b-=impar.n;
        if(b>=impar.n)b-=impar.n;
        N* a=origen.sitio(i);
        N* v=impar.sitio(b);
        if(libre) {
            if(primer) {
                // El bit se elige ahora. Se liberan los dos hijos.
                for(int d=0;d<n;++d) {
                    a[2*l+d]=a[d];
                    a[l+d]=d<h?v[d]:0;
                }
                sumar(a,a,v,n,h);
            } else {
                for(int f=0;f<3;++f)sumar(a+f*l,a+f*l,v+f*t,n,h);
            }
            continue;
        }
        auto tr=tabla[N(r)*u%origen.m];
        // Cada cálculo lee el mismo primer hijo antes de sobrescribirlo.
        // Con la exigencia nueva, el hijo de 0 puede estar en la posición 1.
        N temp[18];
        for(int f=0;f<3;++f) {
            int g=f|int(s<=GRANDE),m=primer?0:g;
            bool no=s>=tr.directo&&g!=3&&s>CHICO&&(!primer||!(g&1));
            int c=m|tr.prohibido(s);
            bool si=s>=tr.directo&&g!=3&&c!=3&&s>=tr.extra&&(!primer||!(g&2));
            sumar(temp+l*f,no?a+l*m:vacio,si?v+t*c:vacio,n,h);
        }
        for(int f=0;f<3;++f)copy_n(temp+l*f,n,a+l*f);
    }
}
void seguir(int j,int hilos) {
    if(j+2<=ALTO)filas[j+2].soltar();
    int primero=piso(j)+1,ultimo=min(ALTO,j);
    if(!filas[primero].n)filas[primero].crear(primero);
    Fila otra;
    if(ultimo==ALTO)otra=filas[ALTO];
    #pragma omp parallel num_threads(hilos)
    for(int w=primero;w<=ultimo;++w) {
        auto& sig=w<ALTO?filas[w+1]:otra;
#ifdef PISO_SIGNO
        if(cifra(j,w)>GRANDE+17*(GRANDE-CHICO))
#else
        if(cifra(j,w)>GRANDE+(nivel[w]+1)*(GRANDE-CHICO))
#endif
            retroceder<true>(j,w,filas[w],sig);
        else retroceder<false>(j,w,filas[w],sig);
    }
}
struct Total {
    array<N,6> a{};
    void agrega(const N* v,int l,N factor) {
        Ancho c=0;
        for(int i=0;i<6;++i) {
            c+=a[i];
            if(i<l)c+=Ancho(v[i])*factor;
            a[i]=N(c);
            c>>=64;
        }
        assert(!c);
    }
    string decimal() {
        string s;
        bool queda;
        do {
            Ancho c=0;
            queda=false;
            for(int i=5;i>=0;--i) {
                c=(c<<64)+a[i];
                a[i]=N(c/10); c%=10;
                queda|=bool(a[i]);
            }
            s+=char('0'+int(c));
        }while(queda);
        reverse(s.begin(),s.end());
        return s;
    }
};
int bandera(int z,int f) {
    int m=f/2;
    assert(m==0 || (m<=2)==(z%3==2));
    return (f%2) | (m?1+(m-1)%2:0);
}
void consultar(Total& c,int j,int w,int z,int f,N factor) {
    if(f==3)return;
    auto& fila=filas[w];
    int u=N(dos[j])*z%fila.m;
    assert(u%3!=0 && fila.n>0);
    c.agrega(fila.sitio(orden(u),f),fila.l,factor);
}
void larga(const char* archivo) {
    ifstream datos(archivo);
    Total c;
    int w,z,f;
    N v;
    while(datos>>w>>z>>f>>v)consultar(c,68,w,z,f,v);
    assert(datos.eof());
    cout<<"68 0 0 0 "<<c.decimal()<<'\n';
}
} // namespace
#ifndef EXPORTAR_PUERTO
int main(int argc,char**argv) {
    assert(argc==4 || argc==5);
    int k=stoi(argv[1]),hilos=stoi(argv[2]);
    assert(hilos>=1&&hilos<=12);
    iniciar(k);
    inicio(hilos);
    ifstream datos(argv[3]);
    int j,w,z,f,t=T;
    bool especial=argc==5;
    while(datos>>j>>w>>z>>f) {
        assert(16<=j&&j<=t&&piso(j)<w&&w<=min(ALTO,j));
        while(t>j) {
            if(t==68 && especial)larga(argv[4]);
            --t;
            seguir(t,hilos);
        }
        Total c;
        consultar(c,j,w,z,bandera(z,f),1);
        cout<<j<<' '<<w<<' '<<z<<' '<<f<<' '<<c.decimal()<<'\n';
    }
    assert(datos.eof() && t==16);
}
#endif
