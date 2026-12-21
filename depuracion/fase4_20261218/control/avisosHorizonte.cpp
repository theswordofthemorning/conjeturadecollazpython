// Diferencias sucesivas. El control más largo se añade de izquierda
// a derecha. Cada consulta se evalúa con el futuro anterior sin cambios.
#define SOLO_TABLAS_INICIALES
#include "consultaInicialA.cpp"
#include <map>
#include <unordered_set>

namespace Horizonte {
using namespace Interior;
using namespace std;
constexpr int J=36;
constexpr N mascara=(N(1)<<J)-1;
N escala[51];
int ULT;
struct Aviso {N x;int j,antes,despues;};
vector<N> inicios;
vector<int> banderas;
vector<N> vueltas[50];
unordered_set<N> anulados[50];
vector<vector<Aviso>> peticiones;

int avanzar(int j,int w,int z,int i,int f,int k){
    if(f==3)return 3;
    int s=cifra(j,w);
    if(s<=0||s<g[k][z])return 3;
    if(s<=GRANDE)f|=1;
    if(f==3)return 3;
    if(z%3==1){
        if(f&(1<<i))return 3;
        f=0;
    }
    if(!i)return s<=CHICO?3:f;
    if(s+GRANDE<g[k+1][3*z+1])return 3;
    if(s+GRANDE<g[k+1][3*z+2])f|=2;
    if(s-CHICO<g[k][(z-1+(z%2?0:pot[k]))/2])f|=1;
    return f;
}

void rama(vector<Aviso>& pedidos,N x,int j,int w,N z,int f){
    for(int i=0;i<2;i++){
        int a=avanzar(j,w,z%59049,i,f,10);
        if(a==3)continue;
        int b=avanzar(j,w,z%pot[K],i,f,K);
        assert((a|b)==b);
        N r=(z&1)^i,y=x+(r<<j);
        if(a!=b){
            bool sigue=true;
            for(int d=J+1;d<=j;d++)if(anulados[d].count(y% (N(1)<<d))){
                sigue=false;break;
            }
            if(!sigue)continue;
            pedidos.push_back({y,j+1,a,b});
        }
        if(j+1<ULT&&b<3){
            N t=z+r*escala[w];
            assert(t<(N(1)<<61));
            t=i?(3*t+1)/2:t/2;
            rama(pedidos,y,j+1,w+i,t,b);
        }
    }
}

void emitir(vector<Aviso>& pedidos,N x,int n){
    // Para cada retiro posterior se devuelve la diferencia de todas
    // las puertas nuevas hasta e inclusive su último paso.
    N z=(x/65536+1)*N(43046721)-1;
    Ancho u=z;
    int w=16,a=1,b=1;
    for(int j=16;j<n;j++){
        int i=u%2;
        a=avanzar(j,w,u%59049,i,a,10);
        if(a==3)return;
        int k=(J<=j&&j<ULT)?K:10;
        b=avanzar(j,w,u%pot[k],i,b,k);
        assert((a|b)==b);
        if(j+1>=ULT&&a==b)return;
        w+=i;
        u=i?(3*u+1)/2:u/2;
    }
    if(a!=b)pedidos.push_back({x,-n,a,b});
}

void generar(int h,const char* prefijos,const char* archivo){
    ifstream f(prefijos),v(archivo);
    N x;
    string s;
    banderas.resize(1<<(J-16));
    while(f>>x>>s>>s>>s){
        assert(x%65536==65535&&x<=mascara);
        inicios.push_back(x);
        banderas[x>>16]=1;
    }
    assert(f.eof()&&inicios.size()==433970);
    int todos=0;
    while(v>>x){
        int n=34+(x/32)%32;
        x/=1024;
        assert(35<=n&&n<=49&&x%65536==65535&&x<(N(1)<<n));
        ++todos;
        if(n<=J||!banderas[(x&mascara)>>16])continue;
        vueltas[n].push_back(x);
        if(n<ULT)anulados[n].insert(x);
    }
    assert(v.eof()&&todos==5162173);
    N m=N(pot[K])<<(ULT-J);
    escala[0]=1;
    for(int w=1;w<=50;++w)escala[w]=3*escala[w-1]%m;
    peticiones.resize(h);
    #pragma omp parallel num_threads(h)
    {
        auto& p=peticiones[omp_get_thread_num()];
        #pragma omp for schedule(dynamic,128)
        for(unsigned a=0;a<inicios.size();++a){
            N x=inicios[a],z=(x/65536+1)*N(43046721)-1;
            int w=16,t=1;
            for(int j=16;j<J;j++){
                int b=z&1;
                t=avanzar(j,w,z%59049,b,t,10);
                w+=b;
                z=b?(3*z+1)/2:z/2;
            }
            assert(t!=3&&w>=23);
            rama(p,x,J,w,z%m,t);
        }
        for(int j=J+1;j<=49;++j){
            #pragma omp for schedule(static)
            for(unsigned i=0;i<vueltas[j].size();++i)emitir(p,vueltas[j][i],j);
        }
    }
    map<int,vector<N>> ordenadas;
    for(auto& lista:peticiones)for(auto [u,n,a,b]:lista)ordenadas[n].push_back(u*16+4*a+b);
    for(auto& [n,lista]:ordenadas){
        sort(lista.begin(),lista.end());
        cerr<<"Fecha "<<n<<" correcciones "<<lista.size()<<'\n';
        for(N t:lista)cout<<n<<' '<<t/16<<' '<<t/4%4<<' '<<t%4<<'\n';
    }
}
}

int main(int argc,char**argv){
    using namespace Horizonte;
    assert(argc==6);
    int h=stoi(argv[1]);K=stoi(argv[2]);ULT=stoi(argv[3]);
    assert(h>=1&&h<=6&&K>=10&&K<=16&&J<ULT&&ULT<=49);
    formar(h);
    generar(h,argv[4],argv[5]);
}
