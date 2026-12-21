// Codex B. Cargar la capa 49 de quince tritos y bajar a los cortes 23 o superiores.
// FISICA usa T^j x y el resto de sus palabras. La otra ruta reconstruye las
// elevaciones de 2^j T^j x, comprueba las repetidas y opera en base 2^64.
#include <cstring>
#include <cstdint>
#ifdef FISICA
#include "inversion.hpp"
using namespace Fisica;
#else
#include "motor.hpp"
#endif

namespace Recuperar {
using namespace std;
void leerFila(ifstream& g,int w){
    int cab[4];
    g.read(reinterpret_cast<char*>(cab),sizeof(cab));
    int n=cab[1],h=cab[2],sueltas=cab[3];
    assert(g&&cab[0]==w&&n==1062882&&h==(389-w)/32+1&&0<=sueltas&&sueltas<=2*n);
    auto& a=filas[w];
#ifdef FISICA
    a.crear(w);
    assert(a.h==h&&a.n==n&&a.altura==9);
    a.usados=sueltas;
    int* v=a.variantes.get();
    auto* principal=a.normal.get();
    auto* extra=a.mas.get();
#else
    vector<int> indices(n);
    vector<uint32_t> base(3*n*h),extras(3*sueltas*h);
    int* v=indices.data();
    auto* principal=base.data();
    auto* extra=extras.data();
#endif
    g.read(reinterpret_cast<char*>(v),4*n);
    g.read(reinterpret_cast<char*>(principal),12*h*n);
    g.read(reinterpret_cast<char*>(extra),12*h*sueltas);
    assert(g);
    for(int i=0;i<n;++i)assert(v[i]==-1||(v[i]>=0&&(v[i]>>1)+((v[i]&1)?8:2)<=sueltas));
#ifndef FISICA
    a.reservar(w);
    assert(a.n==n&&a.l==(h+1)/2);
    #pragma omp parallel for schedule(static) num_threads(4)
    for(int i=0;i<n;i++){
        int m=a.donde[i+1]-a.donde[i];
        for(int d=0;d<9;d++){
            int z=U(centro(i)+a.m*d)*mitad[49]%a.alto;
            int u=coord(z%a.m),k=v[u];
            int r=(k<0)?0:(z/a.m)%(k&1?9:3);
            const uint32_t* limite=r?extra+3*h*((k>>1)+r-1):principal+3*h*u;
            U* p=a.celdas(a.donde[i]+d%m);
            for(int f=0;f<3;f++){
                if(d<m)memcpy(p+f*a.l,limite+f*h,4*h);
                else assert(!memcmp(p+f*a.l,limite+f*h,4*h));
            }
        }
    }
#endif
}

int calcular(int argc,char** argv){
    assert(argc==4);
    ifstream f(argv[1],ios::binary),p(argv[2]);
    int hilos=stoi(argv[3]);
    assert(hilos>=1&&hilos<=8);
    int j,w,z,b,ultimo=49,menor=49;
    vector<array<int,3>> consultas[50];
    while(p>>j>>w>>z>>b){
        assert(23<=j&&j<=ultimo&&j>=w&&w>4961*j/7863&&z%3);
        consultas[j].push_back({w,z,b});
        menor=ultimo=j;
    }
    assert(p.eof()&&menor>=23);
    double inicio=omp_get_wtime();
#ifdef FISICA
    preparar(15);
    for(int i=15;i<256;i++){cifras[i]=15;modulo[i]=tres[15];}
#else
    construir(15,13,hilos);
#endif
    for(int w=31;w<=49;++w)leerFila(f,w);
    assert(f.peek()==char_traits<char>::eof());
    for(int j=49;j>=menor;--j){
        if(j<49){
#ifdef FISICA
            filas[j+2]=Banda{};
            for(int w=4961*j/7863+1;w<=j;w++)avanzar(j,w,hilos);
#else
            retrocede(j,hilos);
#endif
        }
        for(auto [w,z,b]:consultas[j]){
            auto v=consulta(j,w,z,b);
            cout<<j<<' '<<w<<' '<<z<<' '<<b<<' '<<v<<'\n';
        }
        if(j==49||j==menor||j%10==0)
            cerr<<"fecha "<<j<<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
    }
    return 0;
}
}
int main(int argc,char** argv){return Recuperar::calcular(argc,argv);}
