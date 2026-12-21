// Consultas físicas en la salida, tramos iniciales con u = 2^j Z.
// Se calculan las tres condiciones de un mismo prefijo de una vez.
#define EXPORTAR_PUERTO
#include "unSigno.cpp"

namespace {
namespace Interior {
using namespace std;
using Triple=array<Total,3>;
struct Peticion {
    int j,w,z;
    vector<int> modos;
    Triple suma;
};
vector<uint16_t> g[18];
int K,fin,pot[18],dosa[70],desa[70],cap[70];
void formar(int h){
    pot[0]=1;
    for(int i=1;i<=K+1;i++)pot[i]=3*pot[i-1];
    g[0].resize(1);
    for(int k=1;k<=K+1;k++){
        const int m=pot[k-1];
        g[k].resize(3*m);
        #pragma omp parallel for num_threads(h) schedule(static)
        for(int z=1;z<3*m;z++)if(z%3){
            int a=0;
            for(int l=(z%3==1?2:1);GRANDE-CHICO*l+2902*(k-1)>a;l+=2){
                N y=((N(z)<<l)-1)/3;
                a=max(a,GRANDE-CHICO*l+g[k-1][y%m]);
            }
            assert(a>=g[k-1][z%m]&&a<65535);
            g[k][z]=uint16_t(a);
        }
    }
    for(int i=0;i<70;++i){
        cap[i]=min(K,i);
        if(!i)dosa[i]=desa[i]=1;
        else{
            dosa[i]=2*dosa[i-1]%pot[K];
            desa[i]=(desa[i-1]+(desa[i-1]%2)*pot[K])/2;
        }
    }
}

Triple contar(int j,int w,int u){
    Triple r;
    if(j==fin){
        auto& b=filas[w];
        int i=orden(u%b.m);
        for(int f=0;f<3;f++)copy_n(b.sitio(i,f),b.l,r[f].a.begin());
        return r;
    }
    int s=cifra(j,w),k=cap[w],m=pot[k];
    assert(s>0&&u<m&&u%3);
    bool resuelve=(u%3==dosa[j]%3);
    int b=0;
    bool impar=true;
    if(s<=2902*(k+1)+CHICO){
        int z=N(u)*desa[j]%m;
        if(s<g[k][z])return r;
        impar=s+GRANDE>=g[k+1][3*z+1];
        if(impar){
            int y=(z-1+(z%2?0:m))/2;
            b=int(s-CHICO<g[k][y])|2*int(s+GRANDE<g[k+1][3*z+2]);
        }
    }
    const bool pide=s<=GRANDE;
    if(s>CHICO&&(!resuelve||!pide)){
        auto par=contar(j+1,w,u);
        for(int f=0;f<3;f++){
            int a=f|int(pide);
            if(a!=3&&(!resuelve||!(a&1)))r[f]=par[resuelve?0:a];
        }
    }
    if(impar&&b!=3){
        auto hijo=contar(j+1,w+1,(3*u+dosa[j])%pot[cap[w+1]]);
        for(int f=0;f<3;f++){
            int a=f|int(pide);
            int t=(resuelve?0:a)|b;
            if(a!=3&&(!resuelve||!(a&2))&&t!=3)
                r[f].agrega(hijo[t].a.data(),6,1);
        }
    }
    return r;
}

void ejecutar(int h,const char* consultas,const char* tabla){
    iniciar(10);
    ifstream e(tabla,ios::binary),f(consultas);
    for(int w=43;w<=68;w++){
        auto& a=filas[w];
        a.crear(w);
        assert(a.l==6&&a.m==59049);
        for(int z=1;z<a.m;z++)if(z%3){
            int u=N(dos[68])*z%a.m;
            e.read(reinterpret_cast<char*>(a.sitio(orden(u))),144);
        }
    }
    assert(e&&e.peek()==char_traits<char>::eof());
    vector<Peticion> pendientes;
    int actual=68,j,w,z,m;
    while(f>>j>>w>>z>>m){
        assert(j>=23&&j<=actual&&piso(j)<w&&w<=j);
        if(j>=fin){
            while(actual>j)seguir(--actual,h);
            Total c;
            consultar(c,j,w,z,bandera(z,m),1);
            cout<<j<<' '<<w<<' '<<z<<' '<<m<<' '<<c.decimal()<<'\n';
        }else{
            if(pendientes.empty()||pendientes.back().j!=j||pendientes.back().w!=w||pendientes.back().z!=z)
                pendientes.push_back({j,w,z,{},{}});
            pendientes.back().modos.push_back(m);
        }
    }
    assert(f.eof());
    while(actual>fin)seguir(--actual,h);
    formar(h);
    #pragma omp parallel for num_threads(h) schedule(dynamic,64)
    for(unsigned i=0;i<pendientes.size();++i){
        auto& t=pendientes[i];
        int u=N(t.z)*dosa[t.j]%pot[cap[t.w]];
        t.suma=contar(t.j,t.w,u);
    }
    for(const auto& t:pendientes)for(int a:t.modos){
        int b=bandera(t.z,a);
        Total c;
        if(b<3)c=t.suma[b];
        cout<<t.j<<' '<<t.w<<' '<<t.z<<' '<<a<<' '<<c.decimal()<<'\n';
    }
    cerr<<"Grupos de consultas iniciales "<<pendientes.size()<<'\n';
}
}

} // namespace
#ifndef SOLO_TABLAS_INICIALES
int main(int argc,char**argv){
    using namespace Interior;
    assert(argc==6);
    int h=stoi(argv[1]);
    K=stoi(argv[2]);fin=stoi(argv[3]);
    assert(1<=h&&h<=6&&10<=K&&K<=16&&23<fin&&fin<=68);
    ejecutar(h,argv[4],argv[5]);
}
#endif
