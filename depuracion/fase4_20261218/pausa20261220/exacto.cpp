#include <cstdint>
#include <iostream>
#include <array>
#include <algorithm>
#include <vector>
#include <cassert>
#include <utility>
#include <omp.h>
using namespace std;
using U=uint64_t;
using Entero=__uint128_t;
constexpr U R=U(1)<<30;
constexpr U S=U(1)<<44;

vector<U> potencias(int d,U c){
    vector<U> a{c};
    for(int k=0;k<d;++k) {
        int m=a.size();
        vector<U> b(3*m,c);
        U maximo=*max_element(a.begin(),a.end());
        for(int x=0;x<3*m;++x) {
            int y=x;
            for(U q=2;c*q<3*maximo+R;q*=2) {
                if(y%3==2) {
                    U p=3*a[((2*y-1)/3)%m]+R;
                    if(p>b[x]*q) {
                        assert(p%q==0);
                        b[x]=p/q;
                    }
                }
                y=(2*y)%(3*m);
            }
        }
        a=move(b);
    }
    return a;
}
int indice(int r){return r/3*2+r%3-1;}
struct Paso {
    int i; U alto;
};
struct Cero {int lo,hi,p,q;};

void imprime(Entero u) {
    if(u>9) imprime(u/10);
    cout<<int(u%10);
}

int main(int argc,char**argv){
    assert(argc==7);
    int d=atoi(argv[1]), malla=atoi(argv[2]), techo=atoi(argv[3]),fin=atoi(argv[4]),hilos=atoi(argv[5]);
    U c=atoi(argv[6])*(R/4);
    assert(1<=d && d<=11 && malla>0 && (malla&(malla-1))==0 && malla<=8192 && techo<=31 && 6*R/4<=c && c<=4*R);
    auto w=potencias(d,c);
    int M=w.size(),n=M*2/3;
    int L=techo*malla;
    vector<U> precio(fin);
    for(U& p:precio){ cin>>p; assert(p<=S && cin); }
    vector<U> escalas;
    for(int j=0;j<techo;j++)
        for(int i=malla;i<2*malla;i++)escalas.push_back((i*(R/malla))<<j);
    vector<U> cola;
    vector<int> diez;
    for(int j=0;j<L;++j){
        U y=(3*escalas[j]+R)/2;
        auto z=lower_bound(escalas.begin(),escalas.end(),y);
        diez.push_back(z-escalas.begin());
        cola.push_back((j/malla+1)*24*S);
    }
    vector<int> primero(n),iz(n),de(n);
    vector<U> cargas(size_t(n)*L);
    for(int z=1;z<M;++z)if(z%3){
        int i=indice(z);
        primero[i]=upper_bound(escalas.begin(),escalas.end(),w[z])-escalas.begin();
        int a=(z+(z%2)*M)/2;
        int b=(3*z+1)%M;
        b=(b+(b%2)*M)/2;
        iz[i]=indice(a); de[i]=indice(b);
        assert(w[z]<=2*w[a]);
        U low=w[b],high=(3*w[z]+R)/2;
        assert(high<escalas.back());
        if(low<high) {
            for(int t=upper_bound(escalas.begin(),escalas.end(),w[b])-escalas.begin(); t<L && low<high;++t){
                U siguiente=min(high,escalas[t]);
                cargas[size_t(de[i])*L+t]+=siguiente-low;
                low=siguiente;
            }
        }
    }
    vector<U> r(size_t(n)*L),s(size_t(n)*L);
    for(int i=0;i<n;++i)
        for(int j=primero[i];j<L;++j)
            r[size_t(i)*L+j]=cola[j];
    for(int k=fin-1;k>=0;--k){
        #pragma omp parallel for schedule(static) num_threads(hilos)
        for(int i=0;i<n;++i){
            auto a=&r[size_t(iz[i])*L],b=&r[size_t(de[i])*L],v=&s[size_t(i)*L];
            for(int j=primero[i];j<L;++j){
                U e=j<malla?0:a[j-malla],o=diez[j]==L ? cola.back()+24*S : b[diez[j]];
                v[j]=precio[k]+((e+o+1)>>1);
            }
        }
        r.swap(s);
    }
    Entero suma=0;U masa=0;
    for(size_t i=0;i<r.size();i++) {suma+=Entero(cargas[i])*r[i];masa+=cargas[i];}
    cout<<M<<" "<<*max_element(w.begin(),w.end())<<" "<<masa<<" ";imprime(suma);cout<<endl;
}
