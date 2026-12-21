// Codex B. Segundo cálculo por las paridades de q y la inversa de F.
// Conserva el primer tope de las nueve ramas y sus clases iniciales.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <set>
#include <vector>
#include <unordered_map>
#include <algorithm>
using namespace std;
using N=uint64_t;
using A=__uint128_t;
int J,Q;
N potencia[30],inv[30],fin[30];
struct Tramo {int q; N y;};
struct Base {int b;N z;vector<Tramo> tramos;};
vector<Base> datos;
unordered_map<N,int> indices;
vector<N> m[10];
N total=0;
void preparar(){
    potencia[0]=1;
    for(int i=0;i<=27;i++){
        if(i)potencia[i]=potencia[i-1]*3;
        N a=1;
        for(int n=0;n<6;n++)a*=2-a*potencia[i];
        assert(a*potencia[i]==1);
        inv[i]=a;fin[i]=(N(1)<<i)-1;
    }
    vector<pair<int,N>> lista={{0,1}};
    for(int i=0;i<J;i++){
        vector<pair<int,N>> nueva;
        for(auto [k,a]:lista){
            nueva.emplace_back(k+1,2*a);
            if(a%3==1)nueva.emplace_back(k,(2*a+1)/3);
        }
        swap(lista,nueva);
    }
    for(auto [k,a]:lista){assert(k<=9&&a<=(N(1)<<k));m[k].push_back(a);}
}
void palabra(int q,int p,A aditivo){
    // y único, 0 <= y < 2^q y T^q y = (3^p y + aditivo)/2^q.
    if(potencia[p]>(N(1)<<q)){
        N y=(N(-aditivo)*inv[p])&fin[q];
        A u=A(potencia[p])*y+aditivo;
        assert(y%4==3&&!(u&fin[q]));
        N z=u>>q;
        assert(z<potencia[p]&&z>0);
        for(int k=0;k<=J&&k<p&&potencia[p-k]>(N(1)<<q);k++){
            int b=p-k;
            for(N a:m[k]){
                if((z+a)%potencia[k])continue;
                N x=(z+a)/potencia[k]-1;
                assert(x<potencia[b]);
                int r=x%9;
                if(r%3!=0&&r!=1&&r!=7)continue;
                N clave=potencia[b]+x;
                auto [it,nuevo]=indices.try_emplace(clave,int(datos.size()));
                if(nuevo)datos.push_back({b,x,{}});
                datos[it->second].tramos.push_back({q,y});
                total++;
            }
        }
    }
    if(q==Q||potencia[p+Q-q]<(N(1)<<Q))return;
    palabra(q+1,p,aditivo);
    palabra(q+1,p+1,3*aditivo+(A(1)<<q));
}
using Relojes=array<int,9>;
void agregar(Relojes& d,N x,const Base& punto){
    assert(x%potencia[punto.b]==punto.z);
    N a=x/potencia[punto.b]%9;
    for(auto [q,y]:punto.tramos){
        int f=(y+(a<<q))%9;
        d[f]=min(d[f],q);
    }
}
void juntar(){
    int record[9];fill_n(record,9,Q+1);
    set<pair<int,N>> prefijos[9];
    for(const auto& dato:datos){
        int b=dato.b;
        N x=dato.z;
        int r=x%9;
        Relojes parte;
        parte.fill(Q+1);
        for(int k=2;k<=b-2;k++){
            auto it=indices.find(potencia[k]+x%potencia[k]);
            if(it!=indices.end())agregar(parte,x,datos[it->second]);
        }
        auto it=indices.find(potencia[b-1]+x%potencia[b-1]);
        for(int c=0;c<9;c++){
            N t=x+c*potencia[b];
            Relojes actuales=parte;
            if(it!=indices.end())agregar(actuales,t,datos[it->second]);
            int anterior=*max_element(actuales.begin(),actuales.end());
            agregar(actuales,t,dato);
            int q=*max_element(actuales.begin(),actuales.end());
            if(q>=anterior||q>record[r])continue;
            if(q<record[r]){prefijos[r].clear();record[r]=q;}
            prefijos[r].emplace(b+2,t);
        }
    }
    for(int r=0;r<9;r++)
        for(auto [q,x]:prefijos[r])
            cout<<J<<','<<r<<','<<record[r]<<','<<q<<','<<x<<'\n';
}
int main(int argc,char**argv){
    assert(argc==3);
    Q=stoi(argv[1]);J=stoi(argv[2]);
    assert(2<=Q&&Q<=25&&0<=J&&J<=5);
    preparar();
    palabra(2,2,5);
    cerr<<"J "<<J<<" L "<<Q<<" palabras "<<total<<'\n';
    juntar();
}
