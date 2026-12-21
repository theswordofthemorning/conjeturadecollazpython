// La lista de pares (e,h) de cada destino sólo depende de la
// cabecera binaria. Comparar todos los pares antes de identificar listas.
#include "semillasCorte.cpp"
#include "bandasCorte.cpp"
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <omp.h>

int main(int argc,char** argv) {
    using namespace std;
    using namespace SemillasCorte;
    assert(argc==5);
    int j=stoi(argv[1]),hilos=stoi(argv[2]);
    assert(16<=j&&j<=34&&1<=hilos&&hilos<=12);
    Tabla inversa;
    BandasCorte::Tabla directa;
    set<N> visibles;
    ifstream f(argv[3]);
    string s;
    getline(f,s);
    assert(s=="cabecera,libre,izquierda,derecha");
    while(getline(f,s)) {
        replace(s.begin(),s.end(),',',' ');
        istringstream l(s);
        N x;
        string b;
        l>>x>>b;
        assert(l && x%65536==65535 && x<(N(1)<<34));
        if(b!="0")visibles.insert(x% (N(1)<<j));
    }
    assert(f.eof()&&!visibles.empty());
    vector<N> x(visibles.begin(),visibles.end());
    vector<Firma> resultados(x.size());
    #pragma omp parallel for num_threads(hilos) schedule(dynamic,16)
    for(int i=0;i<int(x.size());++i) {
        auto a=inversa.calcular(j,x[i]);
        auto b=directa.calcular(j,x[i]);
        if(a!=b) {
            cerr<<"Diferencia en "<<x[i]<<'\n';
            abort();
        }
        resultados[i]=move(a);
    }
    ofstream tabla(argv[4]);
    map<Firma,int> grupos;
    set<Par> pares;
    int binarias=0;
    for(int i=0;i<int(x.size());++i) {
        auto& u=resultados[i];
        auto [it,nueva]=grupos.emplace(u,grupos.size());
        cout<<x[i]<<' '<<it->second<<'\n';
        if(u[2]==todas || (u[0]==todas&&u[1]==todas))++binarias;
        if(nueva) {
            tabla<<it->second;
            for(auto& v:u) {
                tabla<<' '<<v.size();
                for(auto [e,h]:v) {
                    tabla<<' '<<e<<' '<<h;
                    if(e>=0)pares.emplace(e,h);
                }
            }
            tabla<<'\n';
        }
    }
    cerr<<x.size()<<" prefijos, "<<grupos.size()<<" ternas de listas, "
        <<pares.size()<<" pares, "<<binarias<<" retiradas directas o dobles.\n";
}
