// Segunda cuenta de las clases y primera contribución posible de un desvío.
// Enumera los códigos de la palabra por separado de los términos iniciales.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

using N=uint64_t;
using E=__uint128_t;
constexpr N A=3206175906594816ULL;
constexpr int Q=22;
struct Cuenta {
    N tres[Q+1]{1}, inversa[87]{1}, tot[Q+1]{};
    map<int,vector<N>> raices;
    vector<N> desvios, marcados, grandes;
    N total=0, previos=0;

    Cuenta() {
        for(int q=1;q<=Q;++q) tres[q]=tres[q-1]*3;
        for(int j=1;j<=86;++j)
            inversa[j]=(inversa[j-1]+(inversa[j-1]%2)*tres[Q])/2;
        assert((E(1)<<86)<A*E(tres[Q]) && A*E(tres[Q])<(E(1)<<87));
        marcados.resize((tres[20]+63)/64);
    }

    void agregar(int q,N k) {
        ++tot[q];
        assert(k<tres[q]);
        if(q>20) {
            assert(q==22);
            grandes.push_back(k);
            return;
        }
        for(N i=k;i<tres[20];i+=tres[q]) {
            N &u=marcados[i/64], b=N(1)<<(i%64);
            if(!(u&b)) {
                ++total;
                u|=b;
            }
        }
    }

    void recorrer(const vector<N> &c,int j,int q,N b) {
        // 3^q*m = 2^j*(k-c0)-b en residuos ternarios. b se reduce a cada paso.
        if((E(1)<<j)<A*E(tres[q])) {
            N a=E(b)*inversa[j]%tres[q];
            for(N x:c) agregar(q,(x+a)%tres[q]);
            return;
        }
        if(q<Q) {
            for(int d=1; j+d+(Q-q-1)<=86; ++d)
                recorrer(c,j+d,q+1,((b<<d)+tres[q])%tres[Q]);
        }
    }

    void ejecutar() {
        string linea;
        while(getline(cin,linea)) {
            if(linea.compare(0,5,"raiz,")!=0) continue;
            replace(linea.begin(),linea.end(),',',' ');
            int j,d;
            string r;
            N z,y;
            istringstream f(linea);
            f>>r>>j>>z>>y>>d;
            assert(f && !z && j>=54 && j<=64);
            if(d) {
                assert(j==64);
                desvios.push_back(y);
            } else {
                raices[j].push_back((tres[Q]-E(y)*inversa[j]%tres[Q])%tres[Q]);
            }
        }
        assert(desvios.size()==3 && raices.size()==11);
        for(auto &r:raices) recorrer(r.second,r.first,0,0);
        for(int q=1;q<=Q;++q) cout<<"palabras,"<<q<<','<<tot[q]<<'\n';
        sort(grandes.begin(),grandes.end());
        auto fin=unique(grandes.begin(),grandes.end());
        grandes.erase(fin,grandes.end());
        auto cubierto=[&](N k) {
            N i=k%tres[20];
            return (marcados[i/64]>>(i%64))%2==1;
        };
        for(N k:grandes) previos+=cubierto(k);
        N nuevos=grandes.size()-previos;
        cout<<"directa,"<<total<<','<<grandes.size()<<','<<previos<<','<<nuevos<<','
            <<9*total+nuevos<<'\n';
        vector<N> vistos;
        for(N y:desvios) {
            N k=(tres[Q]-E(y+1)*inversa[64]%tres[Q])%tres[Q];
            bool previo=cubierto(k) || binary_search(grandes.begin(),grandes.end(),k);
            assert(find(vistos.begin(),vistos.end(),k)==vistos.end());
            vistos.push_back(k);
            cout<<"desvio,"<<y<<','<<k<<','<<int(previo)<<'\n';
        }
    }
};

int main() {
    Cuenta cuenta;
    cuenta.ejecutar();
}
