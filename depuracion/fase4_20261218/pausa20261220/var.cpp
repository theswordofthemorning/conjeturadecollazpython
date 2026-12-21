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

int atenuar=0,tope=0,ajuste=0;
vector<U> potencias(int d,U c,U impar=R){
    vector<U> a{c};
    for(int k=0;k<d;++k) {
        int m=a.size();
        if (impar&&k<d/2){
            int cambio=atenuar;
            if(k==0) cambio+=ajuste;
            for(auto& u:a)u=max(U(R),U(int64_t(u)+cambio*(int64_t(R)/16)));
        }
        vector<U> b(3*m,c);
        U maximo=*max_element(a.begin(),a.end());
        for(int x=0;x<3*m;++x) {
            int y=x;
            for(U q=2;c*q<3*maximo+impar;q*=2) {
                if(y%3==2) {
                    U p=3*a[((2*y-1)/3)%m]+impar;
                    if(p>b[x]*q) {

                        b[x]=p/q;
                    }
                }
                y=(2*y)%(3*m);
            }
        }
        if(impar && tope)for(auto &u:b)u=min(u,U(tope)*R);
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
    cin>>atenuar>>tope>>ajuste;
    assert(argc==9);int e=atoi(argv[7]),largo=atoi(argv[8]);
    int d=atoi(argv[1]), malla=atoi(argv[2]), techo=atoi(argv[3]),fin=atoi(argv[4]),hilos=atoi(argv[5]);
    U c=atoi(argv[6])*(R/4);
    assert(1<=d && d<=16 && malla>0 && (malla&(malla-1))==0 && malla<=8192 && techo<=31 && 6*R/4<=c && c<=4*R);
    auto w=potencias(d,c);
    auto g=potencias(d,R,0);
    auto a0=potencias(e,c);int m=a0.size();int M=w.size(),n=m*2/3;
    int L=techo*malla;
    vector<U> precio(fin+10);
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
    struct Fila {size_t idx; U masa;};
    struct Carga {int i;U inf,sup,fac;};
    array<vector<Carga>,11> filas;
    for(int z=1;z<m;z++)if(z%3){
        int i=indice(z);
        primero[i]=upper_bound(escalas.begin(),escalas.end(),a0[z])-escalas.begin();
        int a=(z+(z%2)*m)/2;
        int b=(3*z+1)%m;
        b=(b+(b%2)*m)/2;
        iz[i]=indice(a); de[i]=indice(b);
    }
    for(int z=1;z<M;++z)if(z%3){
                int a=(z+(z%2)*M)/2;
        int b=(3*z+1)%M;
        b=(b+(b%2)*M)/2;
        if(w[z]>2*w[a])return 1;
        U low=w[b],high=(3*w[z]+R)/2;
        assert(high<escalas.back());
        if(low<high) {

                int j=63-__builtin_clzll(g[z])-30;
                U fr=(g[z]-(R<<j))>>(j+10);
                assert(((R<<j)+(fr<<(j+10)))<=g[z] && fr<(U(1)<<20));
                int i=b;
                filas[j].push_back({i,low,high,(U(1)<<20)-fr});
                if(fr>0)filas[j+1].push_back({i,low,high,fr});
        }
    }
    vector<U> r(size_t(n)*L),s(size_t(n)*L);
    for(int i=0;i<n;++i)
        for(int j=primero[i];j<L;++j)
            r[size_t(i)*L+j]=cola[j];
    Entero suma=0;Entero masa=0;
    for(int k=fin-1;k>=largo-10;--k){
        #pragma omp parallel for schedule(static) num_threads(hilos)
        for(int i=0;i<n;++i){
            auto a=&r[size_t(iz[i])*L],b=&r[size_t(de[i])*L],v=&s[size_t(i)*L];
            for(int j=primero[i];j<L;++j){
                U e=j<malla?0:a[j-malla],o=diez[j]==L ? cola.back()+24*S : b[diez[j]];
                v[j]=precio[k+10]+((e+o+1)>>1);
            }
        }
        r.swap(s);
        if(k<=largo){
        auto calc=[&](auto&& self,int z,int paso,U low,U high,U den) ->Entero {
            if(low>=high)return 0;
            if(paso){
                int a=(z+(z%2)*M)/2;
                int b=(3*z+1)%M; b=(b+(b%2)*M)/2;
                return self(self,a,paso-1,max(low/2,w[a]),(high+1)/2,den)+self(self,b,paso-1,max((3*low+R)/2,w[b]),(3*high+R+1)/2,den*3);
            }
            int i=indice(z%m);
            assert(high<escalas.back());
            Entero cobro=0;
            for(int t=upper_bound(escalas.begin(),escalas.end(),low)-escalas.begin(); t<L && low<high;++t){
                U siguiente=min(high,escalas[t]);
                cobro+=Entero(siguiente-low)*r[size_t(i)*L+t];
                low=siguiente;
            }
            return (cobro+den-1)/den;
        };
        for(auto [z,low,high,fac]:filas[largo-k]){
            masa+=Entero(fac)*(high-low);
            suma+=fac*calc(calc,z,largo,low,high,1);
        }
        }
    }
    cout<<M<<" "<<*max_element(w.begin(),w.end())<<" ";imprime(masa);cout<<" ";imprime(suma);cout<<endl;
}
