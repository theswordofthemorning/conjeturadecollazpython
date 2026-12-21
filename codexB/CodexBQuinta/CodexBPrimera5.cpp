// Codex B. Ultima salida desde un menor. Bloques exactos para enteros concretos.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using N=uint64_t;
using G=__uint128_t;
constexpr int INI=24, SALTO=12, M=1<<SALTO;
constexpr int MAX=4096;

N X,W;
int record=0;
struct Formula {
    N umbral;
    uint32_t inicio, escala;
};
Formula tabla[M];
vector<N> visita[M];
N obs[MAX],antes[INI+1];
G acelerar(G z){return z%2?(3*z+1)/2:z/2;}

void preparar(){
    for(int i=0;i<M;i++){
        N z=i,delta=M,piso=0;
        for(int k=0;k<SALTO;k++){
            assert(delta%2==0);
            delta=(z%2?3:1)*delta/2;
            z=acelerar(z);
            if(z<X)piso=max(piso,(X-z+delta-1)/delta);
        }
        assert(z<(1ull<<32)&&delta<(1ull<<32));
        tabla[i]=Formula{piso,uint32_t(z),uint32_t(delta)};
    }
}

void reversas(int i,G v){
    // Cualquier encuentro de longitud positiva <= 24 desde un menor
    // se detectaría ya aquí. Se conservan los de los próximos 12 pasos.
    assert(v>=X);
    if(i>0&&i<=SALTO){assert(v<(G(1)<<64));visita[v%M].push_back(N(v));}
    if(i==INI)return;
    assert(v<(G(1)<<110));
    reversas(i+1,2*v);
    if(v%3==2)reversas(i+1,(2*v-1)/3);
}

void comprobar(int i,G z){
    if(z<(G(1)<<64))for(N a:visita[N(z)%M]){
        if(z==a){
            cerr<<"Encuentro al partir de "<<a<<" tras "<<i<<" pasos.\n";
            abort();
        }
    }
}
inline void remate(N z0){
    G z=z0;
    int i=INI;
    while(true){
        const N v=N(z)%M;
        const auto& b=tabla[v];
        if(!visita[v].empty())comprobar(i,z);
        const G q=z>>SALTO;
        if(q<b.umbral){
            if(i+SALTO>record){
                int j=i;
                do{z=acelerar(z);j++;}while(z>=X&&j<i+SALTO);
                assert(z<X);
                record=max(record,j);
            }
            obs[i/SALTO]++;
            return;
        }
        assert(z<(G(1)<<120));
        z=q*b.escala+b.inicio;
        i+=SALTO;
        assert(i<MAX);
    }
}

// Los estados z+delta*j para j<n están exactamente en la capa i.
void dividir(int i,N z,N delta,N n){
    assert(n>0);
    antes[i]+=n;
    if(i==INI){
        assert(G(z)+G(n)*delta<(G(1)<<64));
        for(;n;n--,z+=delta)remate(z);
        return;
    }
    for(int a=0;a<2;a++){
        N m=(n+1-a)/2;
        if(!m)continue;
        assert(G(z)+delta<(G(1)<<62)&&delta<(1ull<<60));
        N u=z+a*delta;
        N b=acelerar(u),v=delta*(u%2?3:1);
        N k=b<X?(X-b+v-1)/v:0;
        if(k<m)dividir(i+1,b+k*v,v,m-k);
    }
}

int main(int argc,char** argv){
    assert(argc==3);
    X=stoull(argv[1]);
    W=stoull(argv[2]);
    assert(X>1&&W>=X&&X<1ull<<40&&W<1ull<<43);
    preparar();
    reversas(0,W);
    dividir(0,1,1,X-1);
    assert(antes[0]==X-1);
    for(int d=0;d<=INI;d++){
        if(d%INI==0)cout<<X<<','<<W<<','<<d<<','<<antes[d]<<'\n';

    }
    N s=antes[INI];
    for(int j=INI; j<MAX && s; j+=SALTO){
        assert(s>=obs[j/SALTO]);
        s-=obs[j/SALTO];
        if((j+SALTO)%INI==0||!s)cout<<X<<','<<W<<','<<((j+SALTO+INI-1)/INI)*INI<<','<<s<<'\n';
    }
    assert(s==0);
    cerr<<X<<','<<record<<'\n';
    return 0;
}
