// Codex B. Resto ordinario b del último tramo que lleva m+2 impares.
// El tramo final se recorre con (3M-1)/2. Se para al gastar k pares.
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <array>
#include <vector>
#include <string>
using namespace std;
using U=uint64_t;
struct Fila{
    int a,q,b,k;
    U m;
    int l;
    bool operator<(const Fila& r)const{return array<int,3>{a,q,b}<array<int,3>{r.a,r.q,r.b};}
};
int longitud(U M,int k){
    int i=0;
    while(M>1 && k>0){
        assert(M<(U(1)<<60));
        ++i;
        if(M%2)M=(3*M-1)/2;
        else {M/=2;--k;}
    }
    return M==1&&k==0?i:-1;
}
int main(int argc,char** argv){
    assert(argc==3);
    int Q=stoi(argv[1]),hilos=stoi(argv[2]);
    assert(4<=Q&&Q<=30&&1<=hilos&&hilos<=10);
    U tres[31]={1};
    for(int i=1;i<=30;i++)tres[i]=3*tres[i-1];
    vector<Fila> total;
    #pragma omp parallel num_threads(hilos)
    {
        vector<Fila> lista;
        for(int q=2;q<=Q;q++){
            int B=(8*(U(1)<<q))/9;
            #pragma omp for schedule(static)
            for(int b=1;b<B;b+=2){
                U u=b;
                int k=-2;
                for(int i=0;i<q;i++){
                    k+=u%2;
                    u=u%2?(3*u+1)/2:u/2;
                }
                if(k<0)continue;
                for(int a:{0,1,3,6,7}){
                    if(9*U(b+1)>(U(a+1)<<q))continue;
                    if(tres[k]*(a+1)<=u)continue;
                    U m=tres[k]*(a+1)-u;
                    if(m>(U(1)<<k))continue;
                    int l=longitud(m,k);
                    if(l<0)continue;
                    lista.push_back({a,q,b,k,m,l});
                }
            }
        }
        #pragma omp critical
        total.insert(total.end(),lista.begin(),lista.end());
    }
    sort(total.begin(),total.end());
    for(auto f:total)cout<<f.a<<' '<<f.q<<' '<<f.b<<' '<<f.k<<' '<<f.m<<' '<<f.l<<'\n';
}
