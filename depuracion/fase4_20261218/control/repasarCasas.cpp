// Reconstrucción por palabras inversas. Al llegar a J se ejecutan
// a la vez el estado libre y los otros dos con un veto añadido.
// También se recuentan las intersecciones con cada cilindro parcial.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"
#include <map>
#include <set>
#include <sstream>
#include <tuple>

namespace Repaso {
using namespace PalabrasSigno;
using Triple=array<Contador,3>;
using Clave=array<int,4>;
using Nodo=pair<int,N>;
using Mixta=tuple<N,int,N,int,N>;
using Ancho=__uint128_t;
int fecha;
int interna=10,hasta=23,tardia=13;
int profundidad(int i,int w){
    if(i>=23&&i<hasta)return min(w,interna);
    return w>=256?1:min(tardia,max(10,w-58));
}
map<N,int> inicial;
map<Clave,Contador> respuestas;
map<N,set<Nodo>> excluidas;
vector<Mixta> mixtas;

N reducir(N x,int k){
    assert(k>=16&&k<=389);
    return k>=64?x:x&((N(1)<<k)-1);
}

Contador numero(const string& s){
    Contador r;
    for(char c:s){
        assert('0'<=c&&c<='9');
        N t=c-'0';
        for(U& a:r.digitos){t+=N(a)*10; a=U(t); t>>=32;}
        assert(t==0);
    }
    return r;
}

void leer(const string& nombre){
    ifstream f(nombre);
    int n,w,z,m;
    string s;
    while(f>>n>>w>>z>>m>>s){
        if(n<16)continue;
        int a=condensar(z,m);
        if(a<0){assert(s=="0");continue;}
        Clave k={n,w,int(z%tres[profundidad(n,w)]),a};
        auto [it,b]=respuestas.emplace(k,numero(s));
        assert(b||it->second.decimal()==s);
    }
    assert(f.eof());
}

void tabla(const string& nombre,int tipo){
    ifstream f(nombre);
    assert(f);
    string s;
    getline(f,s);
    while(getline(f,s)){
        replace(s.begin(),s.end(),',',' ');
        istringstream g(s);
        N r,t,x;
        int b,n,l,w,p;
        g>>r;
        if(!tipo){
            g>>b;
            assert(g&&(b==0||b==1||b==3));
            inicial[r]=(b!=0);
            continue;
        }
        g>>t>>b>>n>>l;
        if(tipo==1)g>>w>>p;
        else b=0;
        g>>x;
        assert(g&&reducir(x,max(16,n))==reducir(r+589824*t,max(16,n)));
        if(b){
            n=max(n,16);
            mixtas.emplace_back(r,b,t%tres[b],n,reducir(x,n));
        }else excluidas[r%65536].emplace(n,reducir(x,n));
    }
}

void cargar(const string& e,const string& pares){
    tabla(e+"/avisos.csv",0);
    tabla(e+"/sociosCompletos.csv",1);
    tabla(e+"/nuevas/familias.csv",2);
    tabla(e+"/sociosMinimos.csv",1);
    for(N x:{652644807919ull,142411890281151ull})excluidas[x%65536].emplace(389,x);
    ifstream f(pares);
    N x,y;
    while(f>>x>>y){
        assert(y<x && (x>>34)==0);
        if(x%65536!=65535)excluidas[x%65536].emplace(34,x);
    }
    assert(f.eof()&&inicial.size()==1360&&mixtas.size()==24);
    assert(excluidas.find(65535)==excluidas.end());
}

// Poner la nueva prohibición en tiempo real incluso para los descuentos.
// Se conserva el entero físico antes de aplicar el módulo de la tabla.
Triple evaluar(N x,int n){
    int w=0;
    Ancho t=x;
    array<int,3> q;
    q.fill(inicial.at(x%65536));
    for(int i=0;i<=n;++i){
        assert(t>0&&t<(Ancho(1)<<124)&&w<=W);
        int b=t%2;
        if(i==fecha)for(int a:{1,2})if(q[a]>=0)q[a]|=a;
        if(i==n)break;
        if(i>=16){
            cifras[w]=profundidad(i,w);
            modulo[w]=tres[cifras[w]];
            int z=int(t%modulo[w]);
            Limites l(i,w,z);
            for(int& u:q)if(0<=u&&u<3){
                int m=l.paso(i,w,z,estado(z,u),b);
                u=condensar(proximo(z,w,b),m);
            }
            if(q[0]<0)return {};
        }
        w+=b;
        t=(b?3*t+1:t)/2;
    }
    Triple r;
    for(int i=0;i<3;++i)if(q[i]>=0&&q[i]<3){
        Clave k={n,w,int(t%tres[profundidad(n,w)]),q[i]};
        if(respuestas.find(k)==respuestas.end()){
            cerr<<"Falta "<<x<<' '<<n<<' '<<w<<' '<<k[2]<<' '<<q[i]<<endl;
            abort();
        }
        r[i]=respuestas.at(k);
    }
    return r;
}

void restar(Triple& q,const Triple& c){
    for(int i=0;i<3;++i){
        N t=0;
        for(int k=0;k<12;++k){
            U& a=q[i].digitos[k];
            t+=c[i].digitos[k];
            U v=U(N(a)-t);
            t=(N(a)<t);
            a=v;
        }
        assert(!t);
    }
}

void control(const Triple& q,istream& f,char sep){
    string s;
    for(int i=0;i<3;++i){
        if(sep==' ')f>>s;
        else getline(f,s,i<2?sep:'\n');
        assert(f&&numero(s).digitos==q[i].digitos);
    }
}

void contrastar(const string& ruta){
    ifstream f(ruta+"/prefijos"),g(ruta+"/mixtas.csv");
    assert(f&&g);
    string s;
    getline(g,s);
    map<pair<N,int>,Triple> extras;
    int cuantas=0;
    for(auto [h,flag]:inicial){
        if(h==65535)continue;
        // Eliminar únicamente los nodos con un antepasado ya retirado.
        const auto& l=excluidas[h];
        set<int> niveles;
        map<N,vector<Nodo>> ramas;
        set<N> ausentes;
        auto retirado=[&](N x,int n){
            for(int k:niveles)if(k<n&&l.count({k,reducir(x,k)}))return true;
            return false;
        };
        for(auto [n,x]:l){
            if(retirado(x,n))continue;
            niveles.insert(n);
            if(n>fecha)ramas[reducir(x,fecha)].emplace_back(n,x);
            else for(N y=x;y<(N(1)<<fecha);y+=N(1)<<n)ausentes.insert(y);
        }
        for(N a=h;a<(N(1)<<fecha);a+=65536){
            if(ausentes.count(a))continue;
            Triple q=evaluar(a,fecha);
            if(ramas.count(a))for(auto [n,x]:ramas[a])restar(q,evaluar(x,n));
            if(q[0].digitos==Contador{}.digitos)continue;
            N v;
            f>>v;
            assert(f&&v==a);
            control(q,f,' ');
            ++cuantas;
        }
        for(auto [r,b,t,n,x]:mixtas){
            if(r%65536!=h||n<=fecha||retirado(x,n+1))continue;
            Triple q=evaluar(x,n);
            for(auto [d,u]:ramas[reducir(x,fecha)])
                if(d>n&&reducir(u,n)==x)restar(q,evaluar(u,d));
            if(q[0].digitos!=Contador{}.digitos)extras[{r,b}]=q;
        }
    }
    int k=0;
    while(getline(g,s)){
        istringstream i(s);
        N u[6];
        for(N& a:u){string c;getline(i,c,',');a=stoull(c);}
        auto [r,b,t,n,x,v]=u;
        auto pos=find(mixtas.begin(),mixtas.end(),Mixta{r,b,t,n,x});
        assert(pos!=mixtas.end()&&v==reducir(x,fecha));
        control(extras.at({r,int(b)}),i,',');
        extras.erase({r,int(b)});
        ++k;
    }
    assert(extras.empty()&&!(f>>s)&&f.eof()&&g.eof());
    cout<<"Comprobados en "<<fecha<<" los "<<cuantas<<" prefijos y "<<k<<" descuentos parciales\n";
}
}

int main(int argc,char**argv){
    using namespace Repaso;
    assert(argc==6||argc==8);
    fecha=stoi(argv[1]);
    assert(16<=fecha&&fecha<=34);
    if(string(argv[4])=="--catorce")tardia=14;
    if(string(argv[4])=="--quince")tardia=15;
    bool completa=tardia>13;
    if(argc==8){
        interna=stoi(argv[6]);hasta=stoi(argv[7]);
        assert(completa&&fecha==23&&10<=interna&&interna<=16&&23<hasta&&hasta<=68);
    }
    preparar(max(interna,tardia));
    cargar(argv[2],argv[3]);
    if(!completa){
        leer(argv[4]);
        leer(string(argv[2])+"/nuevas/respuestas");
    }
    leer(string(argv[5])+"/sB");
    contrastar(argv[5]);
}
