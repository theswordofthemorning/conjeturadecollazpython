// Codex B. Contraste por tablas de ganancia exacta en el sitio físico.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <vector>
#include <string>
#include <iostream>
#include <fstream>
#include <omp.h>
using namespace std;
using U=uint64_t;
struct Ruta {uint8_t p,t;};
int main(int argc,char**argv){
    assert(argc==5);
    int D=stoi(argv[1]),h=stoi(argv[2]);
    assert(2<=D&&D<=18&&1<=h&&h<=10);
    vector<U> tres(D+3,1);
    for(int i=1;i<=D+2;i++)tres[i]=3*tres[i-1];
    vector<Ruta> g(1);
    for(int i=1;i<=D;i++){
        vector<Ruta> salida(tres[i]);
        int nn=tres[i];
        #pragma omp parallel for schedule(static) num_threads(h)
        for(int z=1;z<nn;z++){
            if(z%3==0)continue;
            Ruta r{};
            for(int p=z%3==2?1:2;(U(1)<<p)<tres[i];p+=2){
                const auto& a=g[(((U(z)<<p)-1)/3)%tres[i-1]];
                if((tres[a.p+1]<<r.t)>(tres[r.p]<<(a.t+p))){
                    r.p=a.p+1;r.t=a.t+p;
                }
            }
            assert(r.p<=i&&r.t<=28);
            salida[z]=r;
        }
        g.swap(salida);
    }
    // Todas las posibilidades nuevas deben tener 3^(D+2)>2^(D+q).
    ifstream f(argv[3]);
    array<array<vector<int>,31>,9> filas;
    int a,q,b,k,m,l;
    while(f>>a>>q>>b>>k>>m>>l){
        if(tres[D+2]>(U(1)<<(D+q)))filas[a][q].push_back(b);
    }
    assert(f.eof());
    const int N=tres[D];
    for(int v:{0,1,3,6,7}){
        vector<unsigned char> tabla(N);
        for(int u=4;u<=30;u++){
            if(filas[v][u].empty())continue;
            vector<int> malos;
            for(int j=0;j<N;++j){
                auto r=g[j];
                if(tres[r.p+2]>(U(1)<<(r.t+u)))malos.push_back(j);
            }
            int inv=1;
            for(int i=0;i<u;++i)inv=(inv+N*(inv%2))/2;
            for(int d:filas[v][u]){
                for(int j:malos)tabla[(U(j+N-d)*inv)%N]=1;
            }
        }
        ifstream s(string(argv[4])+"/vetos"+to_string(v),ios::binary);
        vector<unsigned char> contraste(N);
        s.read(reinterpret_cast<char*>(contraste.data()),N);
        assert(s&&s.peek()==char_traits<char>::eof()&&tabla==contraste);
        cout<<v<<' '<<count(tabla.begin(),tabla.end(),1)<<'\n';
    }
}
