// Codex B. Dos cuentas individuales en el tramo positivo de F4-268.
#include <array>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using N=uint64_t;
using G=__uint128_t;
struct Bloque {unsigned peso;G ultima;};
constexpr int D=13;
Bloque saltos[1<<D];
G potencias[D+1];
void preparar(){
    // Las dos mitades de cada número dan p pesos por elevación.
    potencias[0]=1;
    for(int k=0;k<D;k++){
        for(int j=0;j<(1<<k);j++){
            auto [p,z]=saltos[j];
            G alto=z+potencias[p];
            if(alto&1){
                saltos[j+(1<<k)]={p+1,(3*alto+1)/2};
                saltos[j]={p,z/2};
            }else{
                saltos[j+(1<<k)]={p,alto/2};
                saltos[j]={p+1,(3*z+1)/2};
            }
        }
        potencias[k+1]=3*potencias[k];
    }
}
Bloque salto(G u,unsigned t){
    unsigned p=0;
    for(;t>=D;t-=D){
        assert(u<(G(1)<<117));
        auto [a,b]=saltos[unsigned(u%(1<<D))];
        u=b+potencias[a]*(u>>D);
        p+=a;
    }
    if(t){
        unsigned j=u% (1<<t);
        G z=j;
        unsigned b=0;
        for(unsigned l=0;l<t;l++){b+=z%2;z=(z%2?(3*z+1)/2:z/2);}
        u=z+potencias[b]*(u>>t);
        p+=b;
    }
    return {p,u};
}
Bloque fisica(G u,unsigned t){
    unsigned peso=0;
    for(unsigned k=0;k<t;k++){
        assert(u>0&&u<(G(1)<<125));
        if(u%2){peso++;u+=2*u+1;}
        u/=2;
    }
    return {peso,u};
}

int main(int argc,char**argv){
    assert(argc==5);
    unsigned n=stoul(argv[1]),s=stoul(argv[2]),b=stoul(argv[3]),hilos=stoul(argv[4]);
    assert(n>0&&n<400&&s<=153&&b<=100000001&&hilos>0&&hilos<=8);
    preparar();
    unsigned t=n+s;
    vector<unsigned> lista(b);
    #pragma omp parallel for schedule(static) num_threads(hilos)
    for(unsigned i=1;i<b;i++){
        auto [p,x]=fisica(i,t);
        auto [q,y]=salto(i,t);
        assert(p==q&&x==y);
        lista[i]=p;
    }
    vector<unsigned> minimo(t+1),cuenta(t+1),impares(t+1);
    for(unsigned i=1;i<b;i++){
        unsigned p=lista[i];
        cuenta[p]++;
        if(i%2){
            if(!impares[p]++)minimo[p]=i;
        }
    }
    cout<<"peso,total,impares,primer_impar\n";
    for(unsigned i=0;i<=t;i++)if(cuenta[i])
        cout<<i<<','<<cuenta[i]<<','<<impares[i]<<','<<minimo[i]<<'\n';
}
