// Contraste por cifras ternarias en orden natural. Se construye el único
// resto legal en cada paso impar por levantamiento de las tres opciones.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Num=std::int64_t;
using Mas=__uint128_t;
constexpr int corte=13;
constexpr int alto=17;
int P[alto+1];
int rev[15];
vector<int> lista[15][alto+1];
Mas mascaras[5][81];

struct Dato {
    int padre;
    vector<pair<int,Num>> entradas;
    int cubre=0;
};

void sigue(int q,int i,int s,Num r,Num v) {
    if (Num(P[s])*9>(Num(1)<<(q+i))) {
        lista[q][s].push_back(int(r));
        return;
    }
    if (s==alto || Num(P[alto])*9<=(Num(1)<<(q+i+alto-s))) return;
    sigue(q,i+1,s,r,2*v);
    for (Num e=0; e<3; e++) {
        Num X=v+(e<<(q+i));
        if (X%3==2) {
            sigue(q,i+1,s+1,r+e*P[s],(2*X-1)/3);
            return;
        }
    }
    assert(false);
}

void construir(int q) {
    // En la raíz 2^q r, el valor tras la palabra inversa es v.
    // Aumentar r en 3^s aumenta v en 2^(q+i).
    sigue(q,0,0,0,0);
    Num u=1;
    for (int i=0; i<q; ++i) {
        if (u%2) u+=P[alto];
        u/=2;
    }
    rev[q]=int(u);
    for (int s=1; s<=alto; ++s) {
        auto& a=lista[q][s];
        sort(a.begin(),a.end());
        a.erase(unique(a.begin(),a.end()),a.end());
    }
}

int contar(const Dato& datos,vector<Mas>& bits) {
    fill(bits.begin(),bits.end(),Mas(0));
    const Mas todo=(Mas(1)<<81)-1;
    for (auto [q,z]:datos.entradas) {
        int suma=int((-z%P[alto]*rev[q])%P[alto])+P[alto];
        for (int s=1; s<=alto; ++s) {
            if (lista[q][s].empty()) continue;
            int base=suma%P[s];
            for (int f:lista[q][s]) {
                int a=f+base;
                if (a>=P[s]) a-=P[s];
                if (s<=corte) {
                    for (; a<P[corte]; a+=P[s]) bits[a]=todo;
                } else {
                    bits[a%P[corte]]|=mascaras[s-corte][a/P[corte]];
                }
            }
        }
    }
    int n=0;
    for (auto k:bits) n+=__builtin_popcountll(k)+__builtin_popcountll(k>>64);
    return n;
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    P[0]=1;
    for (int i=1; i<=alto; i++) P[i]=3*P[i-1];
    for (int i=1; i<=4; i++) {
        for (int j=0; j<81; j++) mascaras[i][j%P[i]]|=Mas(1)<<j;
    }
    for (int q=4; q<15; q++) construir(q);
    vector<Dato> filas;
    ifstream entrada(argv[1]);
    int r,q;
    Num z;
    while (entrada>>r>>q>>z) {
        assert(q>=4 && q<15 && z>0);
        if (filas.empty() || filas.back().padre!=r) filas.push_back({r,{}});
        filas.back().entradas.emplace_back(q,z);
    }
    assert(!filas.empty());
    #pragma omp parallel
    {
        vector<Mas> bits(P[corte]);
        #pragma omp for schedule(dynamic,2)
        for (size_t i=0; i<filas.size(); i++) filas[i].cubre=contar(filas[i],bits);
    }
    cout<<"r,union17\n";
    for (const auto& f:filas) cout<<f.padre<<','<<f.cubre<<'\n';
}
