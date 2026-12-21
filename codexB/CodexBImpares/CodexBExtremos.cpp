// Codex B. Primeras llegadas a 1 por F con un presupuesto de pares.
// Dos clasificaciones. Sólo se comparten la salida y la igualdad final.
#include <iostream>
#include <vector>
#include <string>
#include <array>
#include <cassert>
#include <cstdint>
#include <omp.h>
using namespace std;
using N=uint64_t;
using G=__uint128_t;
using Par=uint16_t;
using Registro=array<Par,2>;
constexpr Registro VACIO={65535,65535};
struct Control {
    unsigned s;
    vector<Registro> ant;
    unsigned long long pasos=0,comunes=0;
    explicit Control(unsigned tope, unsigned B):s(tope),ant(B,VACIO){}
    void guardar(unsigned i,unsigned p,unsigned e){
        assert(!i || (p<65535&&e<=s));
        ant[i]={Par(p),Par(e)};
    }

    // Rachas máximas de impares y pares. El primer descenso a un u<i
    // permite continuar con un dato ya definitivo.
    static unsigned exponente(G n){
        assert(n);
        if(N(n))return __builtin_ctzll(N(n));
        return 64+__builtin_ctzll(N(n>>64));
    }
    void rachas(){
        G tres[76];
        tres[0]=1;
        for(int i=1;i<=75;i++)tres[i]=tres[i-1]*3;
        guardar(1,0,0);
        for(unsigned i=2;i<ant.size();i++){
            G u=i;
            unsigned p=0,e=0;
            while(true){
                if(u&1){
                    unsigned h=exponente(u-1);
                    assert(h<=75&&((u-1)>>h)<=(~G(0)-1)/tres[h]);
                    u=((u-1)>>h)*tres[h]+1;
                    p+=h;
                }
                assert(!(u&1));
                unsigned a=exponente(u);
                e+=a;
                if(e>s)break;
                u>>=a;
                if(u<i){
                    auto [b,c]=ant[N(u)];
                    if(c+e<=s)guardar(i,b+p,c+e);
                    break;
                }
            }
        }
    }

    // Literal. Se avanza una paridad por vez, sin consultar otros arranques.
    void comprobar(int hilos){
        unsigned long long coste=0,total=0;
        #pragma omp parallel for schedule(dynamic,2048) num_threads(hilos) reduction(+:coste,total)
        for(unsigned i=1;i<ant.size();i++){
            G u=i;
            unsigned a=0,b=0;
            while(u!=1&&b<=s){
                assert(u>0&&u<(G(1)<<125));
                if(u%2==0){u/=2;b++;}
                else {u=(3*u-1)/2;a++;}
            }
            coste+=a+b;
            if(b>s)assert(ant[i]==VACIO);
            else{assert(u==1&&a==ant[i][0]&&b==ant[i][1]);total++;}
        }
        pasos=coste;comunes=total;
    }
    void emitir(){
        cout<<"pares,impares,menor,cantidad\n";
        vector<vector<unsigned>> cuantos(s+1,vector<unsigned>(1024));
        auto cual=cuantos;
        N cantidad=0;
        for(unsigned i=1;i<ant.size();i++)if(ant[i]!=VACIO){
            auto [p,e]=ant[i];
            assert(p<1024&&e<=s);
            if(!cuantos[e][p]++)cual[e][p]=i;
            cantidad++;
        }
        assert(cantidad==comunes);
        for(unsigned e=0;e<=s;e++)for(unsigned p=0;p<1024;p++)if(cuantos[e][p])
            cout<<e<<','<<p<<','<<cual[e][p]<<','<<cuantos[e][p]<<'\n';
        cerr<<"Rutas de 1 a "<<ant.size()-1<<", hasta "<<s<<" pares.\n"
            <<"Completan "<<cantidad<<". Todos los resultados individuales concuerdan.\n"
            <<"Pasos del recorrido literal "<<pasos<<".\n";
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    unsigned B=stoul(argv[1]),s=stoul(argv[2]);
    int hilos=stoi(argv[3]);
    assert(2<=B&&B<=400000001&&s<=153&&1<=hilos&&hilos<=8);
    Control c(s,B);
    c.rachas();
    c.comprobar(hilos);
    c.emitir();
}
