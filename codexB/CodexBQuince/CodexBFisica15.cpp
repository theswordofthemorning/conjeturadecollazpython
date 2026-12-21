// Codex B. Contraste por palabras inversas explícitas y resto físico.
// Las subdivisiones se conservan exactamente cuando se distinguen las sumas.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"
#include "CodexBLectura.hpp"
#include <memory>
#include <cstring>

namespace Fisica {
using namespace PalabrasSigno;
constexpr int bajo=1594323;
struct Banda {
    int n=0,h=0,usados=0,cap=0,altura=0;
    unique_ptr<int[]> variantes;
    unique_ptr<U[]> normal,mas;
    void crear(int w){
        n=2*(min(bajo,modulo[w])/3);
        h=(389-w)/32+1;
        altura=max(1,modulo[w]/bajo);
        assert(altura==1 || altura==3 || altura==9);
        int reservado=altura==1?0:2*n;
        if(n*3*h>cap) {
            cap=n*3*h;
            normal.reset(new U[cap]);
        }
        if(altura>1) {
            if(!variantes)variantes.reset(new int[n]);
            if(reservado*h>capMas) {
                capMas=reservado*h;
                mas.reset(new U[3*capMas]);
            }
        }
        usados=0;
    }
    int capMas=0;
    U *principal(int i) {return normal.get()+3*h*i;}

    // índice -1 sin división, otros índices 2*s (tres posibilidades)
    // o 2*s+1 (nueve). La base ocupa siempre el vector principal.
    inline int ordenZ(int z) const {
        if(altura<2)return 1;
        int x=variantes[iresto(z%bajo)];
        return x<0?1:(x&1?9:3);
    }
    U *leerZ(int z) {
        int i=iresto(z);
        if(i<n)return principal(i);
        int salto=i/n;
        i-=salto*n;
        int x=variantes[i];
        if(x<0)return principal(i);
        if(!(x&1))salto%=3;
        return salto?mas.get()+3*h*((x>>1)+salto-1):principal(i);
    }
    void terminar(int i,U* otras,int niveles) {
        const int t=3*h;
        if(niveles==9){
            niveles=3;
            for(int q=3;q<9;q++)
                if(memcmp(q%3?otras+(q%3-1)*t:principal(i),otras+(q-1)*t,t*sizeof(U))) {
                    niveles=9;
                    break;
                }
        }
        if(niveles==3 && !memcmp(principal(i),otras,t*sizeof(U)) &&
           !memcmp(principal(i),otras+t,t*sizeof(U)))niveles=1;
        if(niveles==1){variantes[i]=-1;return;}
        int sitio;
        #pragma omp atomic capture
        { sitio=usados; usados+=niveles-1; }
        assert((sitio+niveles-1)*h<=capMas);
        copy_n(otras,t*(niveles-1),mas.get()+t*sitio);
        variantes[i]=2*sitio+(niveles==9);
    }
};
Banda filas[W+1],tmp;

void inicializar(int hilos) {
    for(int w=H*4961/7863+1;w<=W;w++) {
        auto& a=filas[w];a.crear(w);
        #pragma omp parallel for schedule(static) num_threads(hilos)
        for(int i=0;i<a.n;i++) {
            U otras[288];
            for(int d=0;d<a.altura;d++) {
                U* r=d?otras+(d-1)*3*a.h:a.principal(i);
                fill_n(r,3*a.h,0);
                int z=i/2*3+i%2+1+d*bajo;
                for(int m=0;m<3;m++)
                    for(int p=0;p<8;p++)if(final(z,w,estado(z,m),p)) {
                        r[m*a.h]=1;
                        break;
                    }
            }
            if(a.altura>1)a.terminar(i,otras,a.altura);
        }
    }
}

inline void combinar(int j,int w,int z,int iz,int de,bool facil,const U* x,
                   const U* y,int h,int l,U* out) {
    int pie[3]={0,1,2},pico[3]={0,1,2};
    if(facil) {
        if(z%3==1) {
            pie[1]=-1;pie[2]=0;
            pico[1]=0;pico[2]=-1;
        }
    } else {
        Limites t(j,w,z);
        for(int m=0;m<3;m++) {
            int f=estado(z,m);
            pie[m]=condensar(iz,t.paso(j,w,z,f,0));
            pico[m]=condensar(de,t.paso(j,w,z,f,1));
        }
    }
    for(int m=0;m<3;m++) {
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
                dest[d]=U(acarreo);acarreo>>=32;
            }
            if(l<h){acarreo+=v[l];dest[l]=U(acarreo);acarreo>>=32;}
            assert(!acarreo);
        }
    }
}

void avanzar(int j,int w,int hilos) {
    auto& a=filas[w];
    auto& b=filas[min(w+1,W)];
    if(!a.n) {
        a.crear(w);
        fill_n(a.principal(0),a.n*3*a.h,0);
        if(a.altura>1)fill_n(a.variantes.get(),a.n,-1);
    }
    tmp.crear(w);
    bool lejos=w>j*4961/7863+8;
    #pragma omp parallel for schedule(static) num_threads(hilos)
    for(int i=0;i<a.n;i++) {
        int z=i/2*3+i%2+1;
        int iz=proximo(z,w,0),de=proximo(z,w,1);
        const U* y=b.leerZ(de);
        combinar(j,w,z,iz,de,lejos,a.leerZ(iz),y,a.h,b.h,tmp.principal(i));
        if(a.altura==1)continue;

        // El hijo par conserva la precisión. En el impar multiplicar
        // por tres quita una de las dos cifras que podían distinguirse.
        int niveles=a.altura;
        if(lejos) {
            niveles=max(a.ordenZ(iz),b.ordenZ(de)==9?3:1);
            assert(niveles<=a.altura);
            if(niveles==1){tmp.variantes[i]=-1;continue;}
        }
        U otras[288];
        for(int d=1;d<niveles;d++) {
            int z2=z+d*bajo,in=proximo(z2,w,0),dn=proximo(z2,w,1);
            const U *y2=d%3?b.leerZ(dn):y;
            assert(d%3||dn==de);
            combinar(j,w,z2,in,dn,lejos,a.leerZ(in),y2,a.h,b.h,otras+(d-1)*3*a.h);
        }
        tmp.terminar(i,otras,niveles);
    }
    swap(tmp,a);
}

string consulta(int,int w,int z,int estado) {
    auto& a=filas[w];
    Contador t;
    int f=condensar(z,estado);
    if(f>=0)copy_n(a.leerZ(z%modulo[w])+a.h*f,a.h,t.digitos.data());
    return t.decimal();
}

void guardar(ofstream& o,int desde,int hasta){
    for(int w=desde;w<=hasta;w++){
        auto& a=filas[w];
        assert(a.altura==1 && a.h<=12);
        for(int i=0;i<a.n;i++)for(int q=0;q<3;q++) {
            U v[12]={};
            copy_n(a.principal(i)+q*a.h,a.h,v);
            o.write(reinterpret_cast<const char*>(v),48);
        }
    }
    assert(o);
}

int calcular(int argc,char** argv){
    assert(argc==4 || argc==5);
    Consultas preguntas;
    if(argc==5)preguntas.abrir(argv[4]);
    int hilos=stoi(argv[1]);
    assert(hilos>=1&&hilos<=10);
    double inicio=omp_get_wtime();
    ofstream f(argv[2],ios::binary),a(argv[3],ios::binary);
    assert(f&&a);
    preparar(15);
    inicializar(hilos);
    preguntas.escribir(H,consulta);
    for(int j=H-1;j>=68;--j) {
        if(j+2<=W)filas[j+2]=Banda{};
        for(int w=j*4961/7863+1;w<=min(j,W);w++)avanzar(j,w,hilos);
        preguntas.escribir(j,consulta);
        if(j%20==0) {
            int mayor=0,partidas=0;
            for(auto& t:filas) {mayor=max(mayor,t.usados);partidas+=t.usados;}
            cerr<<"fecha "<<j<<" divididas "<<partidas<<" máximo "<<mayor<<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
        }
        if(j>=69&&j<=108)guardar(f,69,69);
        if(j==68)guardar(a,43,68);
    }
    f.close();a.close();assert(f&&a);
    return 0;
}
}
int main(int argc,char** argv) {return Fisica::calcular(argc,argv);}
