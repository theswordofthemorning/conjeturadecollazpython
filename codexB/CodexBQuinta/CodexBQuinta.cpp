// Codex B. Tritos condicionados de cuatro progresiones del laboratorio.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <string>
#include <tuple>
using namespace std;
using N=uint64_t;
using G=__uint128_t;
using Hist=vector<N>;
using Puntos=vector<pair<int,N>>;
constexpr int FIN=62;
constexpr int ESC=7863,DOS=4961;
N tres[41],inverso[41][72];
int A,B,K,H;
N modulo;
bool vale(int p,int l){
    assert(p>=0&&p-A<=40&&0<=l&&l<=90);
    if(p>=A)return (G(tres[p-A])<<A)>(G(1)<<l);
    return (G(tres[p])<<A)>(G(tres[A])<<l);
}

struct Calculo {
    Hist filas=Hist(FIN+1,0);
    Puntos anclas;
    vector<unsigned char> descarta;
    explicit Calculo(N n):descarta(n,0){}
    void indicar(N u,int n){
        for(;u<modulo;u+=tres[n])if(!descarta[u]||n<descarta[u])descarta[u]=n;
    }
    void guardar(int l,N z,N n=1){
        filas[l]+=n;
        if(l<=H){
            assert(n==1);
            anclas.emplace_back(l,z%modulo);
        }
    }
    void anotar(const string& a,int r,N t){
        ofstream f(a+"/tritos_"+to_string(r)+"_"+to_string(t),ios::binary);
        f.write(reinterpret_cast<const char*>(descarta.data()),descarta.size());
        f.close();assert(f);
        cout<<r<<','<<t<<','<<A<<','<<B<<','<<H<<','<<anclas.size()<<','
            <<count(descarta.begin(),descarta.end(),0)<<','<<descarta.size()<<'\n';
    }
};

struct Invertir:Calculo{
    using Calculo::Calculo;
    // Se eligen las distancias entre dos inversiones impares consecutivas.
    void primeras(int l,int p,G z){
        assert(!vale(p,l));
        if(p==B){guardar(l,N(z%modulo));return;}
        if(z%3==0||l+B-p>FIN)return;
        if(z%3==1){z*=2;l++;}
        for(;l+B-p<=FIN;z*=4,l+=2){
            assert(z%3==2&&z<(G(1)<<110));
            primeras(l+1,p+1,(2*z-1)/3);
        }
    }
    // El numerador inverso es 2^d (z + 2^l u) - c.
    void seguir(int l,N z,int p,int d,G c){
        if(vale(B+p,l+d)){
            assert(p>0);
            N m=tres[p];
            N a=(N(c%m)+m-N((G(z)<<d)%m))%m;
            N u=N(G(a)*inverso[p][l+d]%m);
            indicar(u,p);
            return;
        }
        if(p==K||!vale(B+K,l+d+K-p))return;
        seguir(l,z,p,d+1,2*c);
        seguir(l,z,p+1,d+1,2*c+tres[p]);
    }
    void ejecutar(N w){
        primeras(0,0,w);
        for(auto [l,z]:anclas)seguir(l,z,0,0,0);
    }
};

struct Recurrencia:Calculo{
    using Calculo::Calculo;
    // Verifica los inicios cortos por pasos individuales.
    void arbol(int l,int p,N z){
        assert(!vale(p,l));
        if(p==B){guardar(l,z);return;}
        if(l+B-p>H || z%3==0)return;
        N u=2*z;
        if(z%3==2)arbol(l+1,p+1,(u-1)/3);
        arbol(l+1,p,u%tres[B+K-p]);
    }
    // Para el histograma se olvidan todos los tritos posteriores.
    void todos(N w){
        using Estado=pair<int,N>;
        map<Estado,N> capa={{{0,w%tres[B]},1}};
        Hist h(FIN+1,0);
        for(int l=1;l<=FIN;l++){
            map<Estado,N> otra;
            for(const auto& r:capa){
                auto [p,z]=r.first;
                N n=r.second;
                if(z%3==0)continue;
                if(l+B-p<=FIN)otra[{p,2*z%tres[B-p]}]+=n;
                if(z%3!=2)continue;
                assert(!vale(p+1,l));
                if(p+1==B)h[l]+=n;
                else if(l+B-p-1<=FIN)otra[{p+1,(2*z-1)/3}]+=n;
            }
            swap(otra,capa);
        }
        for(int l=0;l<=H;l++)assert(filas[l]==h[l]);
        filas=h;
    }
    // Ganancia máxima invirtiendo a lo sumo n impares.
    vector<int> capa(int n,const vector<int>& anterior){
        int m=int(tres[n]);
        assert(3*anterior.size()==N(m));
        vector<int> v(m);
        for(int i=2;i<m;i+=3)v[i]=ESC-DOS+anterior[((2*i-1)/3)%(m/3)];
        int r=1,c=0;
        for(int j=0;j<4*(m/3);j++){
            c=v[r]=max(v[r],c-DOS);
            r=(r+(r%2)*m)/2;
        }
        assert(r==1);
        for(int i=0;i<m;i++){
            int q=i%3==2?ESC-DOS+anterior[((2*i-1)/3)%(m/3)]:0;
            assert(v[i]==max(q,v[(2*i)%m]-DOS));
        }
        return v;
    }
    void ejecutar(N w){
        arbol(0,0,w%tres[B+K]);
        todos(w);
        vector<int> v(1,0);
        for(int k=1;k<=K;k++){
            v=capa(k,v);
            int m=int(tres[k]);
            vector<char> paso(m,0);
            for(auto [l,z]:anclas){
                int precio=(l-A)*DOS-(B-A)*ESC;
                if(k*(ESC-DOS)<=precio)continue;
                int pos=z%m;
                int delta=(N(1)<<l)%m;
                for(int i=0;i<m;i++){
                    if(v[pos]>precio)paso[i]=1;
                    pos+=delta;
                    if(pos>=m)pos-=m;
                }
            }
            for(N x=0;x<modulo;x++)if(!descarta[x]&&paso[x%m])descarta[x]=k;
        }
    }
};

void caso(const string& destino,int r,N t,int a,int b){
    A=a;B=b;
    N x=r+589824*t,w=x;
    for(int i=0;i<A;i++){assert(w%2);w=(3*w+1)/2;}
    assert(B+K<=36&&FIN+B<=90);
    H=B;
    while(vale(B+K,H+1+K))++H;
    assert(H+K<FIN&&H<60&&!vale(B,FIN));
    for(int p=0;p<=B+K;p++)for(int d=0;d<=70;d++)
        assert(vale(p,d)==((p-A)*ESC>(d-A)*DOS));
    Invertir a1(modulo);
    Recurrencia a2(modulo);
    a1.ejecutar(w);
    a2.ejecutar(w);
    sort(a1.anclas.begin(),a1.anclas.end());
    sort(a2.anclas.begin(),a2.anclas.end());
    assert(a1.anclas==a2.anclas&&a1.filas==a2.filas&&a1.descarta==a2.descarta);
    a1.anotar(destino,r,t);
    ofstream f(destino+"/cuenta_"+to_string(t));
    for(int i=0;i<=FIN;i++)if(a1.filas[i])f<<i<<' '<<a1.filas[i]<<'\n';
    f.close();assert(f);
}
int main(int argc,char**argv){
    assert(argc==3);K=stoi(argv[1]);
    assert(1<=K&&K<=16);
    tres[0]=1;
    for(int i=1;i<=40;i++)tres[i]=tres[i-1]*3;
    modulo=tres[K];
    for(int i=1;i<=K;i++){
        inverso[i][0]=1;
        for(int j=1;j<=71;j++){
            N v=inverso[i][j-1];
            inverso[i][j]=(v+(v%2)*tres[i])/2;
        }
    }
    caso(argv[2],524287,32521,4,20);
    caso(argv[2],458751,1671467,4,20);
    caso(argv[2],327679,149333,0,14);
    caso(argv[2],327679,160268,0,14);
    return 0;
}
