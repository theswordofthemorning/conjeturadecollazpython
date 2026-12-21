// Verificación de los intervalos que certifican los cambios de mínimo.
// No usa las listas rotadas. Parte de t módulo 4096 y trata 64
// cocientes a la vez. Las tablas sólo descartan por condiciones necesarias.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <omp.h>

using namespace std;
using N=uint64_t;
using A=__uint128_t;
constexpr int PASOS=13,TAM=1<<PASOS,BAJOS=4096,INICIO=28,FIN=389;
struct Objetivo {N t;int fecha;};
struct Tramo {unsigned w,m,b;};
N tres[31],ventana[29][TAM];
Tramo trozo[TAM];
int peso[FIN+1];

// El archivo indica los primeros w con 3^w>2^j. Para estos j
// la comparación entera coincide con la barrera de la criba.
void tablas(const char* archivo) {
    ifstream umbrales(archivo);
    for (auto& d:peso) {
        umbrales>>d;
        assert(umbrales && d>0);
    }
    tres[0]=1;
    for (int j=1;j<=30;j++) tres[j]=3*tres[j-1];
    int necesario[TAM];
    for (int z=0;z<TAM;z++) {
        unsigned w=0,x=z;
        necesario[z]=peso[INICIO];
        for (int j=1;j<=PASOS;j++) {
            if (x%2==1) {x=3*x+1; w++;}
            x/=2;
            necesario[z]=max(necesario[z],peso[INICIO+j]-int(w));
        }
        trozo[z]={w,unsigned(tres[w]),x};
    }
    for (int w=peso[INICIO];w<=INICIO;w++)
        for (int z=0;z<TAM;z++)
            for (int q=0;q<64;q++)
                if (necesario[(z+tres[w+2]*q)%TAM]<=w)
                    ventana[w][z] |= N(1)<<q;
}

// Fecha de primer rechazo, o h+1 si aún no lo hay. Se mira
// el primer resto 1 donde se resuelve la petición más antigua.
int control(N r,N t,int h) {
    A x=r+N(589824)*t;
    int w=0,espera=-1;
    for (int i=0;i<h;i++) {
        if (i>=16) {
            if (espera<0 && w==peso[i]) espera=i;
            if (espera>=0 && x%3==1) {
                if (x%2==0) return i+1;
                espera=-1;
            }
        }
        if (x%2) {
            assert(x<=(~A(0)-1)/3);
            x=3*x+1;
            ++w;
        }
        x/=2;
        if (i+1>=16 && w<peso[i+1]) return i+1;
    }
    return h+1;
}

// Esta prueba se detiene en el último bloque completo antes de la
// fecha pedida. No se rechaza un parámetro por lo que sucede después.
inline bool pendiente(A z,int w,int h) {
    if (z>=(N(1)<<56)) return true;
    N y=N(z);
    for (int j=INICIO+PASOS;j<=h;j+=PASOS) {
        const auto& a=trozo[y%TAM];
        w+=a.w;
        if (w<peso[j]) return false;
        y=(y/TAM)*a.m+a.b;
        if (y>=(N(1)<<56)) return true;
    }
    return true;
}

N comprobar(N r,const vector<Objetivo>& filas,int h) {
    int k=filas.size();
    assert(k && filas[0].t==0 && filas.back().fecha==h+1);
    assert(filas.back().t<(N(1)<<35));
    for (int i=0;i<k;i++) {
        auto [t,f]=filas[i];
        if (i) assert(t>filas[i-1].t && f>filas[i-1].fecha);
        assert(control(r,t,h)==f);
    }
    int inicio=0;
    while (filas[inicio].fecha<INICIO+PASOS) {
        for (N t=filas[inicio].t+1;t<filas[inicio+1].t;t++)
            assert(control(r,t,filas[inicio].fecha)<=filas[inicio].fecha);
        inicio++;
    }
    N final=filas.back().t;
    N cantidad=0;
    for (N bajo=0;bajo<BAJOS;bajo++) {
        N z=r+589824*bajo;
        int w=0,j=1;
        bool signo=false;
        for (;j<=INICIO;j++) {
            if (j>16) {
                signo|=w==peso[j-1];
                if (z%3==1) {
                    if (signo && !(z&1)) break;
                    signo=false;
                }
            }
            w+=z&1;
            if (j>=16 && w<peso[j]) break;
            z=(z>>1)+(z&1)*(z+1);
        }
        if (j<=INICIO) continue;
        N m=tres[w+2];
        N desde=filas[inicio].t/BAJOS;
        int i=inicio;
        for (N q=desde;bajo+q*BAJOS<final;q+=64) {
            A x=z+A(m)*q;
            N mascara=ventana[w][x%TAM];
            while (mascara) {
                int a=__builtin_ctzll(mascara);
                mascara&=mascara-1;
                N t=bajo+(q+a)*BAJOS;
                if (t>=final) break;
                if (t<filas[inicio].t) continue;
                while (filas[i+1].t<=t) ++i;
                int fin=filas[i].fecha;
                if (!pendiente(x+m*a,w,fin)) continue;
                ++cantidad;
                assert(control(r,t,fin)<=fin);
            }
        }
    }
    return cantidad;
}

#ifndef EXPORTAR_MINIMOS
int main(int argc,char** argv) {
    if (argc!=5) {cerr<<"Uso: contrastarGiro historial pisos fecha hilos\n";return 2;}
    int h=stoi(argv[3]),n=stoi(argv[4]);
    assert(h>=INICIO+PASOS && h<=FIN && 1<=n && n<=12);
    tablas(argv[2]);
    ifstream datos(argv[1]);
    string encabezado;
    getline(datos,encabezado);
    assert(encabezado=="padre,t,rechazo_acotado");
    N r,t;
    int f;
    char a,b;
    map<N,vector<Objetivo>> tabla;
    while (datos>>r>>a>>t>>b>>f) {
        assert(a==',' && b==',' && 1<r && r<589824);
        tabla[r].push_back({t,f});
    }
    assert(datos.eof() && !tabla.empty());
    vector<N> orden;
    for (auto& par:tabla) orden.push_back(par.first);
    const auto& origen=tabla;
    N directos=0;
    int listos=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:directos) num_threads(n)
    for (int i=0;i<int(orden.size());i++) {
        directos+=comprobar(orden[i],origen.at(orden[i]),h);
        int actual;
        #pragma omp atomic capture
        actual=++listos;
        if (actual%500==0) cerr<<"Comprobados "<<actual<<'\n';
    }
    cout<<"Padres "<<listos<<", consultas finales "<<directos<<'\n';
}
#endif
