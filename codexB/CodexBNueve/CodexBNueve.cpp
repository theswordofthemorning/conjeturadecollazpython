// Codex B. Anotar cada imagen por clase de origen. Los tritos bajos
// primero convierten la clase en un intervalo. Un barrido por extremos
// da simultáneamente el menor reloj en las nueve ramas.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <set>
using namespace std;
using N=uint64_t;
using G=__uint128_t;
using C=array<int,9>;
constexpr int INF=31;
constexpr int residuos[]={0,1,3,6,7};
bool laboratorio(int r){return r==0||r==1||r==3||r==6||r==7;}
N tres[33];
int L,J;
vector<N> casos;
N invertir(N n,int b){
    N v=0;
    for(int i=0;i<b;i++){v=3*v+n%3;n/=3;}
    assert(!n);return v;
}
void anotar(int d,int p,N y,N z){
    assert(d>=2&&d<=L+J&&y<(N(1)<<d)&&y%4==3);
    N m=tres[p],h=N(1)<<d;
    assert(z<m&&z%3!=0);
    if(G(m)*(N(1)<<J)<=G(h)*tres[J] || (z+1)%tres[J])return;
    assert(p>J && G(y+1)*tres[J]<G(z+1)*(N(1)<<J));
    int q=d-J,b=p-J;
    if(b<2)return; // q=1 daría x congruente con 2 módulo 3.
    N x=(((z+1)/tres[J])<<J)-1;
    assert(y<x && x<(tres[b]<<J) && b<=q);
    if(!laboratorio(x%9))return;
    N bajo=invertir(x%tres[b],b);
    for(N c=0;c<9;c++){
        N f=(y+h*c)%9;
        N t=(x/tres[b]+(c<<J))%9;
        N a=(bajo*9+(t%3)*3+t/3)*tres[L-b];
        casos.push_back((a<<14)|(N(b+2)<<9)|(f<<5)|q);
    }
}
void visitar(int d,int p,N y,N z){
    anotar(d,p,y,z);
    if(d==L+J || tres[p+L+J-d]<=((N(1)<<L)*tres[J]))return;
    for(N b:{0,1}){
        N v=z+tres[p]*b;
        visitar(d+1,p+(v&1),y+(b<<d),v%2?(3*v+1)/2:v/2);
    }
}
struct Estado{
    int altura=0;
    N fin=0;
    C fechas;
};
array<Estado,33> camino;
int fondo;
N hist[9][33];
array<set<pair<int,N>>,9> raices;
C primero;
void contar(N ini,N fin){
    if(ini>=fin||!fondo)return;
    const auto& actual=camino[fondo];
    int l=*max_element(actual.fechas.begin(),actual.fechas.end());
    if(l==INF)return;
    int i=fondo;
    while(i>1&&*max_element(camino[i-1].fechas.begin(),camino[i-1].fechas.end())<=l)i--;
    int b=camino[i].altura;
    assert(b>=4);
    N x=invertir(ini/tres[L+2-b],b);
    int r=x%9;
    hist[r][l]+=fin-ini;
    if(l>primero[r])return;
    if(l<primero[r]){
        primero[r]=l;
        raices[r].clear();
    }
    raices[r].emplace(b,x);
}
void barrer(){
    sort(casos.begin(),casos.end());
    primero.fill(INF);
    camino[0].fechas.fill(INF);
    camino[0].fin=tres[L+2];
    N pos=0;
    auto avanzar=[&](N hasta){
        while(fondo&&camino[fondo].fin<=hasta){
            contar(pos,camino[fondo].fin);
            pos=camino[fondo].fin;--fondo;
        }
        contar(pos,hasta);
        pos=hasta;
    };
    for(N v:casos){
        int q=v&31,f=(v>>5)&15,b=(v>>9)&31;
        N a=v>>14;
        avanzar(a);
        if(camino[fondo].altura!=b){
            N fin=a+tres[L+2-b];
            assert(a%tres[L+2-b]==0&&camino[fondo].altura<b&&fin<=camino[fondo].fin);
            camino[fondo+1]={b,fin,camino[fondo].fechas};
            ++fondo;
        }
        auto& n=camino[fondo].fechas[f];
        n=min(n,q);
    }
    avanzar(tres[L+2]);
    assert(!fondo);
}
int main(int argc,char**argv){
    assert(argc==3);
    L=stoi(argv[1]);J=stoi(argv[2]);
    assert(2<=L&&L<=25&&0<=J&&J<=5);
    tres[0]=1;for(int i=1;i<=32;i++)tres[i]=3*tres[i-1];
    visitar(2,2,3,8);
    cerr<<"J "<<J<<" L "<<L<<" palabras "<<casos.size()/9<<'\n';
    barrer();
    for(int r:residuos){
        N suma=0;
        int q=primero[r];
        if(q==INF)continue;
        for(auto [b,x]:raices[r]){
            cout<<J<<','<<r<<','<<q<<','<<b<<','<<x<<'\n';
            suma+=tres[L+2-b];
        }
        assert(suma==hist[r][q]);
    }
}
