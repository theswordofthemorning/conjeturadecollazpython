// Multiplicidades de la única cabecera que usa la tabla del vecino.
// Se restan los cilindros disjuntos en sus fechas de entrada.
#define ALTURA_COMO_BIBLIOTECA
#include "directoAltura.cpp"
#include <unordered_map>
#include <map>

namespace {
using Multitud=unordered_map<N,N>;
struct Estado {
    int w,z,v,f;
    N codigo() const {return ((N(w)*59049+z)*128+v)*10+f;}
    static Estado de(N k) {return {int(k/1280/59049),int(k/1280%59049),int(k/10%128),int(k%10)};}
};
Tabla tabla;
array<Multitud,50> descuentos;
bool seguir(Estado& e,int j,int i) {
    e.v=tabla.vecinos[e.v][i];
    e.f=tabla.sucesor(j,e.w,e.z,e.f,i);
    if(e.v==1 || e.f<0)return false;
    e.w+=i;
    e.z=tabla.paso(e.z,i);
    return true;
}

void retirar(N x,int j) {
    assert(x%65536==65535 && x<(N(1)<<j));
    __uint128_t y=(__uint128_t(x/65536+1)*43046721)-1;
    Estado e{16,59048,2,2};
    for(int t=16;t<j;++t) {
        int i=y%2;
        if(!seguir(e,t,i))return;
        y=i?(3*y+1)/2:y/2;
    }
    assert(e.z==int(y%59049));
    ++descuentos[j][e.codigo()];
}
} // namespace

int main(int argc,char**argv) {
    assert(argc==4);
    tabla.cargar(argv[1]);
    ifstream a(argv[2]),b(argv[3]);
    N x,y,n=0,m=0;
    while(a>>x>>y)if(x%65536==65535) {retirar(x,34);++n;}
    while(b>>x) {retirar(x/1024,34+x/32%32);++m;}
    assert(a.eof() && b.eof() && n==128567 && m==5162173);
    Multitud capa;
    capa[Estado{16,59048,2,2}.codigo()]=1;
    for(int j=16;j<68;++j) {
        if(j<=49) for(auto [llave,v]:descuentos[j]) {
            auto it=capa.find(llave);
            assert(it!=capa.end()&&it->second>=v);
            it->second-=v;
        }
        Multitud otra;
        otra.reserve(2*capa.size());
        for(auto [llave,v]:capa)if(v)for(int i=0;i<2;++i) {
            auto e=Estado::de(llave);
            if(seguir(e,j,i))otra[e.codigo()]+=v;
        }
        capa.swap(otra);
    }
    map<array<int,3>,N> final;
    for(auto [llave,v]:capa) {
        auto [w,z,vecino,f]=Estado::de(llave);
        int modo=f/2;
        assert(!modo || (modo<=2)==(z%3==2));
        int marca=f%2 | (modo?1+(modo-1)%2:0);
        if(marca!=3)final[{w,z,marca}]+=v;
    }
    for(auto [k,v]:final)cout<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<v<<'\n';
}
