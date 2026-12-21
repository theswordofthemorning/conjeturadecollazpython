// Codex B. Genera las uniones de columnas ternarias para la prueba global.
// Compilar sin -DNDEBUG. No requiere datos del laboratorio.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
namespace {
using I=__int128_t;
using Clave=pair<int,long>;
using Tramo=pair<int,int>;
constexpr int Q=4782969;
I pot[57];

int invertir(int q,int m){
    int r=0;
    for(;m>1;m/=3,q/=3) r=3*r+q%3;
    return r;
}

void padre(int a){
    vector<int> excluido(Q+1,0);
    map<Clave,vector<Tramo>> tabla;
    for(int e=-10;e<=16;e++){
        const I z=pot[max(0,-e)], t=pot[max(0,e)]*65536;
        int k=0;
        while((z<<(k+1))<=t) k++;
        const I n=z<<k;
        assert(n<=t && 2*n>t && k<=41);
        if(3*n<2*t) continue;
        int minimo[42]={};
        for(int i=1;i<=k;i++)
            while(n*pot[minimo[i]]<(t<<i)) minimo[i]++;
        const int m=int(pot[max(0,e-2)]);
        for(int q=0;q<m;q++){
            const I x1=I(65536)*(a+9*(q+m));
            const I X1=pot[16]*(a+9*(q+m));
            const I base=(n*x1)/t, resto=n*x1-base*t;
            const int ini=invertir(q,m)*(Q/m), fin=ini+Q/m;
            // La condición exacta para s=-1 se debilita usando A<=5/8.
            const int primero=(e==0?1:8*(t-resto)<=5*n?-1:0);
            for(int s=primero;s<=75;s++){
                I y=base-1-s;
                if(k && y%2==0) continue;
                int w=0;
                bool pendiente=false, vale=true;
                for(int i=0;i<k;i++){
                    if(i && w==minimo[i]) pendiente=true;
                    const bool impar=y%2;
                    if(pendiente && y%3==1){
                        if(!impar){vale=false;break;}
                        pendiente=false;
                    }
                    if(impar){y=(3*y+1)/2; w++;}
                    else y/=2;
                    if(w<minimo[i+1]){vale=false;break;}
                }
                if(!vale) continue;
                const int g=16+e-w;
                assert(-9<=g && g<=6);
                const I D=pot[max(0,-g)]*X1-pot[max(0,g)]*(y+1);
                const I den=pot[16+max(0,-g)];
                if(8*D*65536 < -5*den) continue;
                if(D*65536 > 75*den+I(65536)*den/pot[17]) continue;
                assert(-I(1L<<60)<D && D<I(1L<<60));
                if(!D){
                    if(g<=0){excluido[ini]++;excluido[fin]--;}
                } else tabla[{g,long(D)}].push_back({ini,fin});
            }
        }
    }
    vector<int> activos(Q+1);
    int profundidad=0;
    for(int i=0;i<Q;i++){
        profundidad+=excluido[i];
        assert(profundidad>=0);
        activos[i+1]=activos[i]+(profundidad==0);
    }
    assert(profundidad+excluido[Q]==0);
    // La primera fila registra el número de columnas admitidas.
    cout<<a<<" 0 0 "<<activos[Q]<<'\n';
    for(auto& [clave,lista]:tabla){
        sort(lista.begin(),lista.end());
        int hasta=0, cuenta=0;
        for(auto [i,j]:lista){
            if(j<=hasta) continue;
            cuenta+=activos[j]-activos[max(hasta,i)];
            hasta=j;
        }
        assert(cuenta>=0 && cuenta<=activos[Q]);
        if(cuenta) cout<<a<<' '<<clave.first<<' '<<clave.second<<' '<<cuenta<<'\n';
    }
}
}

int main(int argc,char** argv){
    pot[0]=1;
    for(int i=1;i<=56;i++) pot[i]=pot[i-1]*3;
    assert(argc==2);
    const int a=stoi(argv[1]);
    assert(a==1 || a==4 || a==5 || a==7 || a==8);
    padre(a);
}
