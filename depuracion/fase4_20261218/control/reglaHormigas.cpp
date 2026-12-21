// Desigualdad de un solo paso, uniforme incluso al fijar más bits de d.
// Entrada p q m K tope archivo. El coste es q(i+b)-2p.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Celda=uint8_t;

struct Opcion {int indice, coste;};

int main(int argc,char** argv) {
    assert(argc==7);
    int p=stoi(argv[1]),q=stoi(argv[2]),m=stoi(argv[3]);
    int K=stoi(argv[4]),tope=stoi(argv[5]);
    assert(p>0 && 2*p<q && q<=32 && 1<=m && m<=20 && 1<=K && K<=15 && tope>0);
    int M=1<<m,n=(K+1)*M;
    vector<int> tres(K+1,1);
    for (int i=1;i<=K;++i) tres[i]=3*tres[i-1];
    vector<array<Opcion,4>> seguir(n);
    for (int k=0;k<=K;++k) for (int d=0;d<M;++d) {
        for (int alto=0;alto<2;++alto) for (int a=0;a<2;++a) {
            int c=d+alto*M,b=(c+a)%2,h=k+b-a;
            auto& o=seguir[k*M+d][2*alto+a];
            if (h>K) {o={0,10000}; continue;}
            int v=h<0 ? 1-3*c : tres[b]*c+b-tres[h]*a;
            assert(v%2==0);
            int r=((v/2)%M+M)%M;
            o={abs(h)*M+r,q*(a+b)-2*p};
        }
    }
    vector<int> valor(n),proximo(n);
    for (int j=1;j<=tope;++j) {
        int minimo=10000,maximo=0;
        for (int i=0;i<n;++i) {
            auto nuevo=[&](int b) {
                auto [idx,coste]=seguir[i][b];
                return valor[idx]+coste;
            };
            proximo[i]=max({valor[i],min(nuevo(0),nuevo(1)),min(nuevo(2),nuevo(3))});
            minimo=min(minimo,proximo[i]);
            maximo=max(maximo,proximo[i]);
        }
        assert(maximo<255 && minimo==0);
        if (proximo==valor) {
            cout<<"Peso "<<p<<'/'<<q<<", bits "<<m<<", niveles 0 a "<<K
                <<", filas "<<n<<", pasada "<<j<<'\n';
            vector<Celda> bytes(valor.begin(),valor.end());
            ofstream salida(argv[6],ios::binary);
            salida.write(reinterpret_cast<const char*>(bytes.data()),bytes.size());
            assert(salida);
            cout<<"Máximos";
            for (int k=0;k<=K;++k)
                cout<<' '<<*max_element(valor.begin()+k*M,valor.begin()+(k+1)*M);
            cout<<'\n';
            return 0;
        }
        valor.swap(proximo);
    }
    cerr<<"No se estabilizó en el plazo indicado\n";
    return 1;
}
