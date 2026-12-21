// Contrastar las columnas citadas de forma puntual en los 530 sucesores.
#include "progresionRamas.cpp"
#include "semillasRamas.cpp"
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <algorithm>

namespace {
using namespace std;
using U=uint64_t;
int nivel(const ProgresionRamas::Grupo& g,U t,int signo) {
    int m=1;
    for(int b=0;b<=14;++b,m*=3)
        for(int i:{2,signo}){
            const auto& a=g[i][b];
            if(find(a.begin(),a.end(),int(t%m))!=a.end())return b;
        }
    return 15;
}
}

int main(int argc,char** argv) {
    assert(argc==2);
    ifstream f(argv[1]);
    string fila;
    getline(f,fila);
    SemillasRamas::Regla a;
    ProgresionRamas::Paso b;
    int m=0;
    while(getline(f,fila)) {
        replace(fila.begin(),fila.end(),',',' ');
        istringstream s(fila);
        U r,t;
        int u,i,h,k;
        s>>r>>t>>u>>i>>h>>k;
        assert(s&&r>0&&r<589824&&i>=16&&i<389&&u<=14);
        assert(i<=34&&t<(U(1)<<35));
        __uint128_t z=r+589824*t;
        for(int n=0;n<=i;++n) {
            if(n>=16)assert((n==i&&z%3==1&&int(z%2)==h)||(n<i&&z%3==2));
            z=z%2?(3*z+1)/2:z/2;
        }
        assert(nivel(a.clases(r),t,h)==k);
        assert(nivel(b.clases(r),t,h)==k);
        ++m;
    }
    assert(m==530);
    cout<<"Columnas verificadas "<<m<<'\n';
}
