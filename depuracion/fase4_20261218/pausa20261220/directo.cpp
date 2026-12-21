// Verificación hacia delante. Cantidades exactas en unidades de 2^-48.
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <string>
using namespace std;
using U=uint64_t;
using V=__uint128_t;
const U uno=U(1)<<48, costo=U(1)<<44;
const U base=3*uno/2;

struct Historia {
    int M,D;
    vector<U> umbral;
    void explorar(int largo,int peso,int a,int b,U y) {
        if(largo) {
            if(y<=base)return;
            assert(largo<2*D);
            int z=b%a;
            for(int j=0;j<largo;++j)z=(z+(z%2)*a)/2;
            for(int r=z;r<M;r+=a)
                umbral[r]=max(umbral[r],y);
        }
        explorar(largo+1,peso,a,b,y/2);
        if(peso<D)explorar(largo+1,peso+1,3*a,3*b+(1<<largo),(3*y+uno)/2);
    }
    Historia(int n):M(1),D(n){
        for(int i=0;i<D;++i)M*=3;
        umbral.assign(M,base);
        explorar(0,0,1,0,base);
    }
};
void agregar(U &x,U carga){
    assert(x<=UINT64_MAX-carga);
    x+=carga;
}
string entero(V x) {
    return x<10 ? to_string(unsigned(x)) : entero(x/10)+to_string(unsigned(x%10));
}
int main(int argc,char **argv){
    assert(argc==5);
    int d=stoi(argv[1]),p=stoi(argv[2]),h=stoi(argv[3]),k=stoi(argv[4]);
    assert(1<=d&&d<=10&&4<=p&&p<=13&&12<=h&&h<=30&&32<=k&&k<=1024);
    Historia hist(d);
    int m=hist.M,l=1<<p,N=l*h;
    auto pos=[=](U x){
        if(x<uno)return -1;
        int t=bit_width(x)-49;
        U u=uno>>p;
        return int((x+(u<<t)-1)/(u<<t))-l+t*l;
    };
    auto rama=[=](int z,int b){
        int a=z+b*(2*z+1);
        return ((a+(a%2)*m)/2)%m;
    };
    vector<int> piso(m);
    vector<U> actual(size_t(N)*m),luego(actual);
    U carga=0;
    for(int z=0;z<m;z++) {
        U s=hist.umbral[z];
        piso[z]=pos(s);
        if(piso[z]>=0 && U((piso[z]%l)+l)*(uno>>p)<<(piso[z]/l) <=s)
            piso[z]++;
        if(!z || z%3==0)continue;
        int v=rama(z,1);
        U ini=hist.umbral[v],fin=(3*s+uno)/2;
        U x=ini;
        while(x<fin) {
            int i=pos(x+1);
            assert(i>=0 && i<N);
            U y=min(fin,U((i%l)+l)*(uno>>p)<<(i/l));
            assert(y>x);
            agregar(actual[size_t(v)*N+i],y-x);
            agregar(carga,y-x);
            x=y;
        }
    }
    // Índices de la rama impar en las unidades nativas de cada bin.
    vector<int> imp(N);
    for(int i=0;i<N;i++) {
        U n=U(l+i%l)<<(i/l);
        U t=3*n+l;
        int b=bit_width(t)-2-p;
        U paso=U(2)<<b;
        imp[i]=b*l-l+(t+paso-1)/paso;
        assert(imp[i]>i);
    }
    V total=0;
    for(int j=0;j<k;++j) {
        U suma=0,salida=0,precio;
        cin>>precio;
        assert(cin&&precio<=costo);
        for(int z=1;z<m;z++)if(z%3) {
            int v=rama(z,0),w=rama(z,1);
            U *padre=&actual[size_t(z)*N],*par=&luego[size_t(v)*N],*impar=&luego[size_t(w)*N];
            int bajo=piso[v],alto=piso[w];
            for(int i=piso[z];i<N;++i) {
                U a=padre[i];
                if(!a)continue;
                agregar(suma,a);
                padre[i]=0;
                a=(a+1)/2;
                if(i-l>=bajo)agregar(par[i-l],a);
                if(imp[i]>=N)agregar(salida,a);
                else if(imp[i]>=alto)agregar(impar[imp[i]],a);
            }
        }
        total+=V(suma)*precio+V(salida)*costo*24*(h+1);
        luego.swap(actual);
    }
    for(int z=1;z<m;++z)if(z%3)
        for(int i=piso[z];i<N;++i)
            total+=V(actual[size_t(z)*N+i])*costo*24*(i/l+1);
    cout<<m<<" "<<*max_element(hist.umbral.begin(),hist.umbral.end())<<" "<<carga<<" "<<entero(total)<<"\n";
}
