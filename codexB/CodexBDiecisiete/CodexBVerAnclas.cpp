// Codex B. Recuento por saltos completos de impar a impar.
// En los tres ciclos conocidos basta una vuelta tras entrar en él.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    assert(argc==2);
    int Q=atoi(argv[1]);assert(Q==16);
    // Si w/7 alcanza 300, 18*2^16*(24/25)^294 ya es menor que 17.
    vector<array<int,3>> lista;
    int larga=0;
    uint64_t superior=0;
    for(int b=1;b<18*(1<<Q);b+=2){
        uint64_t x=b;
        int d=0,w=0;
        while(x!=1&&x!=5&&x!=17&&w<2100){
            assert(x<(uint64_t(1)<<62));
            x=3*x-1;
            int v=__builtin_ctzll(x);
            x>>=v;
            d+=v;
            ++w;
            superior=max(superior,x);
        }
        if(x==17&&w%7==0){
            int q=d-11*(w/7);
            assert(q>=0&&b>=17);
            if(q<=Q)lista.push_back({q,b,w/7});
        }
        larga=max(larga,w);
    }
    sort(lista.begin(),lista.end());
    for(auto a:lista)cout<<a[0]<<' '<<a[1]<<' '<<a[2]<<'\n';
    cerr<<"Mayor impar intermedio "<<superior<<", máximo en los recorridos "<<larga<<" impares\n";
}
