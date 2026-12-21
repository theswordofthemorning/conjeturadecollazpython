// Codex B. Relee el entero físico de cada prefijo de 34.
// Sólo cuenta la parte binaria, con el aviso que venía de antes de 16.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"
#include <map>
#include <sstream>
#include <set>

namespace Temprana {
using namespace PalabrasSigno;
constexpr int M=59049,ub=39366;
vector<Contador> superficie;
using Triple=array<Contador,3>;
const Contador& contar(int w,int z,int a){
    assert(w>=22&&w<=34&&z%3&&a>=0&&a<3);
    return superficie[((w-22)*ub+iresto(z%M))*3+a];
}
struct Grupo {
    int modo=0,peso=0;
    vector<unsigned char> par;
    void iniciar(int m,int w){
        assert(m==0||m==1||m==3);
        modo=m;peso=w;par.resize(1<<18);
    }
};
map<int,Grupo> datos;
void abrir(const char* avisos,const char* pares,const char* tabla,int minimo,int solo){
    ifstream s(avisos);
    string l;
    getline(s,l);
    while(getline(s,l)){
        replace(l.begin(),l.end(),',',' ');
        istringstream r(l);
        int x,m,i,w,z;
        r>>x>>m>>i>>w>>z;
        assert(r&&x>=1&&x<=65535);
        if(w>=minimo&&(!solo||m)&&x!=65535)datos[x].iniciar(m,w);
    }
    assert(s.eof()&&!datos.empty());
    ifstream p(pares);
    N x,y;
    while(p>>x>>y){
        auto q=datos.find(x%65536);
        if(q==datos.end())continue;
        int h=x>>16;
        assert(!q->second.par[h]&&x<(N(1)<<34)&&y<x);
        q->second.par[h]=1;
        int r=0;
        for(int j=0;j<34;j++){
            r+=int(x%2)-int(y%2);
            x=(x%2?3*x+1:x)/2;
            y=(y%2?3*y+1:y)/2;
        }
        assert(!r&&x==y);
    }
    assert(p.eof());
    ifstream t(tabla,ios::binary);
    superficie.resize(13*ub*3);
    assert(sizeof(Contador)==48);
    t.read(reinterpret_cast<char*>(superficie.data()),48*superficie.size());
    assert(t&&t.peek()==char_traits<char>::eof());
}

Triple evaluar(N x,int modo,int pesoInicio){
    int w=0;
    for(int j=0;j<16;j++){
        w+=int(x%2);
        x=(x%2?3*x+1:x)/2;
    }
    assert(w==pesoInicio);
    int a=modo?1:0;
    assert(estado(x%modulo[w],a)==2*modo);
    int signo=-1;
    for(int j=16;j<34;j++){
        int z=x%modulo[w],b=x%2;
        if(signo<0&&z%3==1)signo=b;
        int e=Limites(j,w,z).paso(j,w,z,estado(z,a),b);
        x=(b?3*x+1:x)/2;
        w+=b;
        a=condensar(x%modulo[w],e);
        if(a<0)return {};
    }
    int z=x%M;
    Triple t;
    t[0]=contar(w,z,a);
    if(signo>=0)t[2-signo]=t[0];
    else for(int m=1;m<=2;m++)if((a|m)!=3)t[m]=contar(w,z,a|m);
    return t;
}

void ejecutar(int k,int hilos) {
    preparar(k);
    for(int w=11;w<=34;w++) {
        cifras[w]=min(w,k);
        modulo[w]=tres[cifras[w]];
    }
    for(const auto& [x,e]:datos){
        Triple saldo;
        int activos=0;
        #pragma omp parallel num_threads(hilos)
        {
            Triple parcial;
            int utiles=0;
            #pragma omp for schedule(static)
            for(int i=0;i<(1<<18);i++)if(!e.par[i]){
                auto a=evaluar((N(i)<<16)+x,e.modo,e.peso);
                utiles+=a[0].digitos!=Contador{}.digitos;
                for(int h=0;h<3;h++)parcial[h].sumar(a[h],12);
            }
            #pragma omp critical
            {
                for(int h=0;h<3;h++)saldo[h].sumar(parcial[h],12);
                activos+=utiles;
            }
        }
        if(e.modo)assert(saldo[0].digitos==saldo[1].digitos&&saldo[2].digitos==Contador{}.digitos);
        cout<<x<<' '<<e.peso<<' '<<e.modo<<' '<<activos;
        for(const auto& t:saldo)cout<<' '<<t.decimal();
        cout<<'\n';
    }
    assert(cout);
}
}
int main(int argc,char**argv) {
    assert(argc==8);
    int k=stoi(argv[1]),h=stoi(argv[2]);
    assert(10<=k&&k<=15&&1<=h&&h<=5);
    Temprana::abrir(argv[3],argv[4],argv[5],stoi(argv[6]),stoi(argv[7]));
    Temprana::ejecutar(k,h);
}
