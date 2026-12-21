// Cotejo de los avisos por comparación directa en una sola fecha.
// Las clases ya retiradas en ese momento se omiten de raíz.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"

namespace Extremo {
using namespace PalabrasSigno;
using Alto=__uint128_t;
constexpr int J=36;
constexpr N mascara=(N(1)<<J)-1;
int hasta,maximo;
Tabla previa;
struct Aviso {int n; N x; int a,b;};
struct Raiz {
    N x;
    vector<pair<N,int>> retiros;
};
vector<Raiz> raices;
vector<int> indice;
vector<vector<Aviso>> saldos;
void cargar(const char* archivo,const char* vueltas){
    ifstream f(archivo),g(vueltas);
    indice.assign(1<<(J-16),-1);
    string linea;
    N x;
    while(f>>x){
        assert(x%65536==65535&&x<=mascara);
        getline(f,linea);
        indice[x>>16]=int(raices.size());
        raices.push_back({x,{}});
    }
    int cuantos=0;
    while(g>>x){
        int n=(x>>5)%32+34;
        x>>=10;
        ++cuantos;
        int i=indice[(x&mascara)>>16];
        if(n>J&&i>=0)raices[i].retiros.emplace_back(x,n);
    }
    assert(f.eof()&&g.eof()&&raices.size()==433970&&cuantos==5162173);
}

void evaluar(vector<Aviso>& datos,const Raiz& r){
    N z=r.x;
    int w=0,f=1;
    for(int j=0;j<J;++j){
        int b=int(z&1);
        if(j>=16){
            int u=z%59049;
            int a=previa.sucesor(j,w,u,estado(u,f),b);
            f=condensar(previa.paso(u,b),a);
            assert(f>=0);
        }
        z=(z+(z&1)*(z+1+z))>>1;
        w+=b;
    }
    assert(w>=23&&w<=J);
    Alto factor=1;
    for(int i=0;i<w;++i)factor*=3;
    int tope=1<<(hasta-J);
    vector<bool> marcar(tope);
    auto final=[&](int n,N x,bool resta){
        Alto t=Alto(z)+factor*(x>>J);
        int p=w,a=f,c=f,v=z%maximo;
        for(int j=J;j<n;j++){
            int b=int(t&1);
            int a0=previa.sucesor(j,p,v%59049,estado(v,a),b);
            if(a0<0)return;
            int nuevo=-1;
            if(c>=0) {
                if(j<hasta)nuevo=Limites(j,p,v).paso(j,p,v,estado(v,c),b);
                else nuevo=previa.sucesor(j,p,v%59049,estado(v,c),b);
            }
            v=proximo(v,p,b);
            a=condensar(v,a0);
            c=condensar(v,nuevo);
            if(a<0)return;
            if(j+1>=hasta&&a==c)return;
            t=(b?3*t+1:t)/2;
            p+=b;
        }
        if(c!=a)datos.push_back({resta?-n:n,x,a,c<0?3:c});
    };
    for(auto [x,n]:r.retiros){
        if(n<=hasta){
            for(int q=int(x>>J);q<tope;q+=1<<(n-J)){
                assert(!marcar[q]);
                marcar[q]=true;
            }
        }else final(n,x,true);
    }
    for(int q=0;q<tope;++q)if(!marcar[q])final(hasta,r.x+(N(q)<<J),false);
}
void generar(int k,int h){
    preparar(k);
    maximo=tres[k];
    for(int w=23;w<=50;++w){
        cifras[w]=k;
        modulo[w]=maximo;
    }
    saldos.resize(raices.size());
    #pragma omp parallel for num_threads(h) schedule(dynamic,128)
    for(unsigned i=0;i<raices.size();++i)evaluar(saldos[i],raices[i]);
    size_t total=0;
    for(auto& v:saldos)for(auto [n,x,a,b]:v){
        assert((a|b)==b);
        cout<<n<<' '<<x<<' '<<a<<' '<<b<<'\n';
        ++total;
    }
    cerr<<"Diferencias terminales "<<total<<'\n';
}
}

int main(int argc,char**argv){
    using namespace Extremo;
    assert(argc==7);
    int h=stoi(argv[1]),k=stoi(argv[2]);
    hasta=stoi(argv[3]);
    assert(1<=h&&h<=6&&10<=k&&k<=16&&J<hasta&&hasta<=49);
    previa.cargar(argv[6]);
    cargar(argv[4],argv[5]);
    generar(k,h);
}
