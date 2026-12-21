// Uniones de las legalidades de los primeros cruces. La cifra ternaria
// menos significativa se pone delante para trabajar con intervalos.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using Natural=std::uint64_t;
struct Clausula {
    int n,r;
};
struct Fila {
    int padre;
    vector<pair<int,Natural>> centros;
    int cubiertos=0;
};

int h;
int t[20];
array<array<int,19>,15> factor;
vector<Clausula> clases[15];

int partir(Natural v, int u, int l) {
    int b=v%t[u];
    while (l--) b=(b+(b&1)*t[u])/2;
    return b;
}

void continuar(int q, int u, int l, Natural b) {
    if (9*Natural(t[u])>(Natural(1)<<(q+l))) {
        clases[q].push_back({u,partir(b,u,q+l)});
        return;
    }
    if (9*Natural(t[h])<=(Natural(1)<<(q+l+h-u))) return;
    if (u==h) return;
    continuar(q,u+1,l+1,2*b+t[u]);
    continuar(q,u,l+1,2*b);
}

void resolver(Fila& f) {
    vector<pair<int,int>> cortes;
    for (auto [q,z]:f.centros) {
        if (clases[q].empty()) continue;
        int s=int((z%t[h])*factor[q][h]%t[h]);
        for (auto [u,r]:clases[q]) {
            int a=r-s%t[u];
            if (a<0) a+=t[u];
            int y=0;
            for (int i=0; i<u; i++) {
                y=y*3+(a%3);
                a/=3;
            }
            cortes.emplace_back(y*t[h-u],(y+1)*t[h-u]);
        }
    }
    sort(cortes.begin(),cortes.end());
    int fin=0;
    for (auto [l,r]:cortes) {
        if (r>fin) {
            f.cubiertos+=r-max(l,fin);
            fin=r;
        }
    }
    assert(f.cubiertos<=t[h]);
}

int main(int argc, char** argv) {
    if (argc!=3) return 2;
    h=stoi(argv[2]);
    assert(h>=2 && h<=17);
    t[0]=1;
    for (int i=1; i<=h; i++) t[i]=3*t[i-1];
    for (int q=4; q<15; q++) {
        factor[q][h]=partir(1,h,q);
        continuar(q,0,0,0);
    }
    ifstream detalle(argv[1]);
    int r,q;
    Natural z;
    vector<Fila> total;
    while (detalle>>r>>q>>z) {
        if (total.empty() || r!=total.back().padre) total.push_back({r,{}});
        assert(4<=q && q<15);
        total.back().centros.emplace_back(q,z);
    }
    assert(!total.empty());
    #pragma omp parallel for schedule(dynamic,4)
    for (size_t j=0; j<total.size(); j++) resolver(total[j]);
    cout<<"r,union"<<h<<'\n';
    for (const Fila& f:total) cout<<f.padre<<','<<f.cubiertos<<'\n';
}
