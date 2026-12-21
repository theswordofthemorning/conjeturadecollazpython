// Verificación por palabras de inversión, con el resto físico z,
// umbrales de peso y sumas en base 2^32. Las peticiones se vuelven
// a interpretar en el autómata previo de diez estados en cada paso.
#define ALTURA_COMO_BIBLIOTECA
#include "directoAltura.cpp"
#include <utility>

namespace PalabrasSigno {
constexpr int H=389,W=258;
N tres[19],inv[30];
int modulo[W+5],cifras[W+5],maxima;
struct Ruta {
    int p=0,l=0;
    int cota(int j) const {
        int i=j-l;
        return p+(i>0?(4961*i)/7863:-1-(4961*(-i))/7863);
    }
};
vector<Ruta> palabras[16];

// Si v impares se han invertido, el candidato es (2^l*z-b)/3^v.
// En cada módulo se conservan los fines de palabra con mayor ganancia.
#ifdef PISO_SIGNO
// Al llegar al número de impares legibles se regalan cinco
// impares más, en cinco sitios. Antes de llegar no hay regalo.
constexpr int reserva=5;
#else
constexpr int reserva=0;
#endif
void construir(int v,int l,N b) {
    if(v==maxima+1 || (N(2)<<(l+reserva))>=tres[maxima+1+reserva])return;
    construir(v,l+1,2*b);
    N c=2*b+tres[v],m=tres[v+1];
    if((N(2)<<(l+reserva))<tres[v+1+reserva]) {
        int resto=(c%m)*inv[l+1]%m;
        auto& p=palabras[v+1][resto];
        if(!p.p || p.l>l+1)p={v+1,l+1};
    }
    construir(v+1,l+1,c);
}

void preparar(int k) {
    assert(k>=10&&k<=13);
#ifdef PISO_SIGNO
    assert(k==11);
#endif
    maxima=k;
    tres[0]=1;
    for(int i=1;i<=18;++i)tres[i]=3*tres[i-1];
    inv[0]=1;
    for(int i=1;i<30;++i)inv[i]=(inv[i-1]+(inv[i-1]%2)*tres[k+1])/2;
    for(int i=0;i<=k+1;++i)palabras[i].resize(tres[i]);
    construir(0,0,0);
#ifdef PISO_SIGNO
    for(int i=k+1;i>=1;--i) {
        for(N v=1;v<tres[i];++v) {
            auto& a=palabras[i][v];
            if(a.p && reserva) {a.p+=reserva; a.l+=reserva;}
            for(int e=i-1;e>=0;--e) {
                const auto& b=palabras[e][v%tres[e]];
                if((tres[a.p]<<b.l)<(tres[b.p]<<a.l))a=b;
            }
        }
    }
#else
    for(int i=1;i<=k+1;++i)
        for(N v=1;v<tres[i];++v) {
            auto& a=palabras[i][v];
            const auto& b=palabras[i-1][v%tres[i-1]];
            if((tres[a.p]<<b.l)<(tres[b.p]<<a.l))a=b;
        }
#endif
    for(int w=0;w<W+5;++w) {
        int a=10;
        if(reserva)a=k;
        else if(w>68)a+=min(w-68,k-10);
        if(w>=256)a=1;
        cifras[w]=a;
        modulo[w]=int(tres[a]);
    }
}
int estado(int z,int a) {
    if(!a)return 0;
    return 2*(a+(z%3==1?2:0));
}

int condensar(int z,int f) {
    if(f<0)return -1;
    int m=f/2;
    assert(m==0 || (m<=2)==(z%3==2));
    if(m>2)m-=2;
    if(f%2&&m==2)return -1;
    return f%2 ? 1:m;
}

inline int proximo(int z,int w,int b) {
    int x=b?3*z+1:z;
    int m=modulo[w+b];
    return ((x+(x%2)*m)/2)%m;
}
struct Limites {
    int directo,uno,bajo,alto;
    Limites(int j,int w,int z) {
        int k=cifras[w];
        directo=palabras[k][z].cota(j);
        uno=palabras[k+1][3*z+1].cota(j)-1;
        int y=(z-1+(z%2?0:modulo[w]))/2;
        bajo=palabras[k][y].cota(j+1);
        alto=palabras[k+1][3*z+2].cota(j)-1;
    }
    int paso(int j,int w,int z,int f,int i) const {
        if(w<=directo)return -1;
        int m=f/2;
        bool exige=f%2||w<=j*4961/7863+1;
        int despues=exige&&z%3==2;
        if(!i) {
            if((exige&&!despues)||m==3||w<=(j+1)*4961/7863)return -1;
            if(m==1 || m==2)despues+=2*(m+2);
        } else {
            if(m==4 || w<=uno)return -1;
            bool a=m==1||w<=bajo,b=m==2||w<=alto;
            if(a&&b)return -1;
            despues+=2*int(a)+4*int(b);
        }
        if(despues==5 || despues==9)return -1;
        return despues;
    }
};

#ifdef PISO_SIGNO
bool final(int z,int w,int f,int) {
    for(int j=389;j<418;++j) {
        if(w>(4961*j+68000)/7863)return true;
        assert(cifras[0]==11 && z<modulo[0]);
        int b=f!=8;
        f=Limites(j,0,z).paso(j,w,z,f,b);
        if(f<0)return false;
        z=proximo(z,0,b);
        w+=b;
    }
    assert(false);
    return false;
}
#else
bool final(int z,int w,int f,int pauta) {
    for(int j=389;j<392;++j) {
        int b=pauta%2;
        pauta/=2;
        f=Limites(j,w,z).paso(j,w,z,f,b);
        if(f<0)return false;
        z=proximo(z,w,b); w+=b;
    }
    return w>palabras[cifras[w]][z].cota(392);
}

#endif
struct Linea {
    int n=0,d=0;
    vector<U> v;
    void reservar(int w) {
        n=modulo[w]/3*2;
        d=(389-w)/32+1;
        v.resize(3*n*d);
    }
    U* posicion(int i,int h) {return &v[(i*3+h)*d];}
};
Linea valores[W+2],temporal;
void arrancar(int hilos) {
    for(int w=389*4961/7863+1;w<=W;++w) {
        auto& t=valores[w];
        t.reservar(w);
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for(int i=0;i<t.n;++i) {
            int z=i/2*3+i%2+1;
            for(int m=0;m<3;++m) {
                int f=estado(z,m);
                for(int a=0;a<(reserva?1:8);++a)if(final(z,w,f,a)) {
                    *t.posicion(i,m)=1;
                    break;
                }
            }
        }
    }
}

void volver(int j,int w,int hilos) {
    auto& a=valores[w];
    auto& b=valores[min(W,w+1)];
    if(!a.n)a.reservar(w);
    temporal.reservar(w);
    int h=temporal.d,l=b.d;
    bool lejos=w>j*4961/7863+8;
    #pragma omp parallel for num_threads(hilos) schedule(static)
    for(int i=0;i<a.n;++i) {
        int z=i/2*3+i%2+1;
        int iz=proximo(z,w,0),de=proximo(z,w,1);
        const U* x=a.posicion(iresto(iz),0);
        const U* y=b.posicion(iresto(de),0);
        U* out=temporal.posicion(i,0);
        int pie[3]={0,1,2},pico[3]={0,1,2};
        if(lejos) {
            if(z%3==1) {
                pie[1]=-1; pie[2]=0;
                pico[1]=0; pico[2]=-1;
            }
        } else {
            Limites p(j,w,z);
            for(int m=0;m<3;++m) {
                int f=estado(z,m);
                pie[m]=condensar(iz,p.paso(j,w,z,f,0));
                pico[m]=condensar(de,p.paso(j,w,z,f,1));
            }
        }
        for(int m=0;m<3;++m) {
            U* dest=out+m*h;
            N acarreo=0;
            if(pie[m]<0&&pico[m]<0) {
                fill_n(dest,h,0);
            } else if(pie[m]<0) {
                copy_n(y+pico[m]*l,l,dest);
                if(l<h)dest[l]=0;
            } else if(pico[m]<0) {
                copy_n(x+pie[m]*h,h,dest);
            } else {
                const U* v=x+pie[m]*h;
                const U* u=y+pico[m]*l;
                for(int d=0;d<l;++d) {
                    acarreo+=N(v[d])+u[d];
                    dest[d]=U(acarreo); acarreo>>=32;
                }
                if(l<h) {acarreo+=v[l]; dest[l]=U(acarreo); acarreo>>=32;}
                assert(!acarreo);
            }
        }
    }
    a.v.swap(temporal.v);
}
void etapa(int j,int hilos) {
    if(j+2<=W) {
        Linea vacia;
        valores[j+2].v.swap(vacia.v);
    }
    for(int w=4961*j/7863+1;w<=min(j,W);++w)volver(j,w,hilos);
}

Contador leer(int w,int z,int f) {
    Contador c;
    if(f<0)return c;
    auto& a=valores[w];
    copy_n(a.posicion(iresto(z%modulo[w]),f),a.d,c.digitos.begin());
    return c;
}
void larga(const char* nombre) {
    ifstream entrada(nombre);
    int w,z,f;
    N multiplicidad;
    Contador saldo;
    while(entrada>>w>>z>>f>>multiplicidad) {
        auto c=leer(w,z,f);
        __uint128_t p=0;
        for(int i=0;i<12;++i) {
            p+=__uint128_t(c.digitos[i])*multiplicidad+saldo.digitos[i];
            saldo.digitos[i]=U(p);
            p>>=32;
        }
        assert(!p);
    }
    assert(entrada.eof());
    cout<<"68 0 0 0 "<<saldo.decimal()<<'\n';
}
int realizar(int argc,char** argv) {
    assert(argc==4||argc==5);
    int k=stoi(argv[1]),hilos=stoi(argv[2]);
    assert(1<=hilos && hilos<=12);
    preparar(k);
    arrancar(hilos);
    ifstream peticiones(argv[3]);
    int fecha=389,j,w,z,f;
    while(peticiones>>j>>w>>z>>f) {
        assert(j<=fecha&&j>=16&&(j*4961/7863)<w&&w<=min(j,W));
        while(fecha>j) {
            if(fecha==68&&argc==5)larga(argv[4]);
            etapa(--fecha,hilos);
        }
        auto v=leer(w,z,condensar(z,f));
        cout<<j<<' '<<w<<' '<<z<<' '<<f<<' '<<v.decimal()<<'\n';
    }
    assert(peticiones.eof()&&fecha==16);
    return 0;
}
}

#ifndef EXPORTAR_PUERTO
int main(int argc,char** argv) {return PalabrasSigno::realizar(argc,argv);}
#endif
