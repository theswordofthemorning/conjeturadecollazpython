// Distribuir las cuentas netas de la cabecera 65535 por prefijos
// y por el signo que aparece a partir del propio corte.
// A: propagar el número de continuaciones que no han sido retiradas.
// B: propagar por separado el número de las que pierde el vecino.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"

namespace CorteVecino {
using namespace PalabrasSigno;
using Entero=__uint128_t;
constexpr int m=59049,n=39366;
using Triple=array<Contador,3>;
Tabla tabla;
int corte;
vector<int> capas[69];
vector<int> indice;
vector<N> retiros[50];
vector<Triple> prefijos,retirar;
vector<Triple> datos;

int piso(int j) {return 4961*j/7863+1;}
int clave(int j,int w,int z,int v) {
    assert(w>=piso(j)&&w<=j&&v>=2&&v<92&&z%3);
    return ((w-piso(j))*n+iresto(z))*90+v-2;
}
struct EstadoCorte {
    int w,z,v;
    EstadoCorte(int j,int k) {
        w=piso(j)+(k/90)/n;
        int i=k/90%n;
        z=i/2*3+i%2+1;
        v=k%90+2;
    }
};

Contador menos(const Contador& a,const Contador& b) {
    Contador t;
    N debe=0;
    for(int i=0;i<12;++i) {
        N c=N(b.digitos[i])+debe;
        debe=N(a.digitos[i])<c;
        t.digitos[i]=U(N(a.digitos[i])-c);
    }
    assert(!debe);
    return t;
}

void cargar(const char* nombre) {
    preparar(10);
    ifstream f(nombre,ios::binary);
    assert(f);
    U uno=1;
    assert(*reinterpret_cast<unsigned char*>(&uno)==1);
    for(int w=piso(68);w<=68;++w) {
        auto& a=valores[w];
        a.reservar(w);
        assert(a.n==n&&a.d<=12);
        for(int i=0;i<n;++i)for(int b=0;b<3;++b) {
            Contador t;
            f.read(reinterpret_cast<char*>(t.digitos.data()),48);
            copy_n(t.digitos.data(),a.d,a.posicion(i,b));
            for(int u=a.d;u<12;++u)assert(!t.digitos[u]);
        }
    }
    assert(f&&f.peek()==char_traits<char>::eof());
}

int cambiar(int j,int w,int z,int b,int f) {
#ifdef CONTRASTE
    int t=Limites(j,w,z).paso(j,w,z,estado(z,f),b);
    return condensar(proximo(z,w,b),t);
#else
    int t=tabla.sucesor(j,w,z,estado(z,f),b);
    return condensar(tabla.paso(z,b),t);
#endif
}

void generar() {
    capas[16].push_back(clave(16,16,m-1,2));
    for(int j=16;j<67;++j) {
        auto& b=capas[j+1];
        b.reserve(2*capas[j].size());
        for(int k:capas[j]) {
            EstadoCorte s(j,k);
            for(int i:{0,1}) {
                int v=tabla.vecinos[s.v][i];
                if(v>1&&cambiar(j,s.w,s.z,i,0)>=0) {
                    int z=tabla.paso(s.z,i);
                    b.push_back(clave(j+1,s.w+i,z,v));
                }
            }
        }
        sort(b.begin(),b.end());
        b.erase(unique(b.begin(),b.end()),b.end());
        b.shrink_to_fit();
    }
    indice.resize((68-piso(68)+1)*n*90);
}

const Contador& valor(int j,int w,int z,int v,int f) {
    int i=indice[clave(j,w,z,v)];
    assert(i>=0&&i<int(capas[j].size())&&capas[j][i]==clave(j,w,z,v));
    return datos[i][f];
}

void capa(int j,int hilos) {
    vector<Triple> nuevos(capas[j].size());
    #pragma omp parallel for num_threads(hilos) schedule(static)
    for(int i=0;i<int(capas[j].size());++i) {
        EstadoCorte s(j,capas[j][i]);
        auto [w,z,v]=s;
        for(int b:{0,1}) {
            int u=tabla.vecinos[v][b],r=tabla.paso(z,b);
#ifdef CONTRASTE
            if(!u||(j==67&&u!=1))continue;
#else
            if(u==1)continue;
#endif
            for(int f=0;f<3;++f) {
                int g=cambiar(j,w,z,b,f);
                if(g<0)continue;
                auto& c=nuevos[i][f];
                if(u<=1 || j==67)c.sumar(leer(w+b,r,g),12);
                else c.sumar(valor(j+1,w+b,r,u,g),12);
            }
        }
    }
    datos.swap(nuevos);
    vector<Triple>().swap(nuevos);
    vector<int>().swap(capas[j+1]);
    for(int i=0;i<int(capas[j].size());++i)indice[capas[j][i]]=i;
    etapa(j,hilos);
}

Contador neto(int j,int w,int z,int v,int f) {
    if(v==1||f==3)return {};
    if(v==0)return leer(w,z,f);
#ifdef CONTRASTE
    return menos(leer(w,z,f),valor(j,w,z,v,f));
#else
    return valor(j,w,z,v,f);
#endif
}

Triple ruta(N x,int j) {
    int w=16,z=m-1,v=2,f=1;
    int signo=-1;
    Entero u=Entero(x/65536+1)*43046721-1;
    for(int i=16;i<j;++i) {
        int b=u%2;
        assert(u%m==unsigned(z));
        if(i>=corte&&signo<0&&z%3==1)signo=b;
        v=tabla.vecinos[v][b];
        f=cambiar(i,w,z,b,f);
        if(v==1 || f<0)return {};
        w+=b;
        z=tabla.paso(z,b);
        u=b?(3*u+1)/2:u/2;
    }
    Triple a;
    a[0]=neto(j,w,z,v,f);
    if(signo<0) {
        a[1]=neto(j,w,z,v,f|1);
        a[2]=neto(j,w,z,v,f|2);
    } else a[2-signo]=a[0];
    return a;
}

void descontar(int j) {
    for(N x:retiros[j]) {
        auto a=ruta(x,j);
        auto& t=retirar[(x/65536)%retirar.size()];
        for(int f=0;f<3;++f)t[f].sumar(a[f],12);
    }
    vector<N>().swap(retiros[j]);
}

void resuelve(int hilos) {
    int d=1<<(corte-16);
    prefijos.resize(d);
    retirar.resize(d);
    generar();
    for(int j=67;j>=corte;--j) {
        capa(j,hilos);
        if(j<=49)descontar(j);
    }
    cout<<"cabecera,libre,izquierda,derecha\n";
    Contador total;
    for(int k=0;k<d;++k) {
        N x=N(65536)*k+65535;
        prefijos[k]=ruta(x,corte);
        cout<<x;
        for(int f=0;f<3;++f) {
            auto a=menos(prefijos[k][f],retirar[k][f]);
            cout<<','<<a.decimal();
            if(!f)total.sumar(a,12);
        }
        cout<<'\n';
    }
    cerr<<"Total "<<total.decimal()<<'\n';
}
}

int main(int argc,char** argv) {
    using namespace CorteVecino;
    assert(argc==7);
    int hilos=stoi(argv[1]);
    corte=stoi(argv[2]);
    assert(1<=hilos&&hilos<=12&&corte>=16&&corte<=34);
    tabla.cargar(argv[3]);
    cargar(argv[4]);
    ifstream p(argv[5]),r(argv[6]);
    N x,y,pares=0,vueltas=0;
    while(p>>x>>y)if(x%65536==65535) {
        retiros[34].push_back(x);
        ++pares;
    }
    while(r>>x) {
        int j=34+x/32%32;
        assert(j>=35&&j<=49);
        retiros[j].push_back(x/1024);
        ++vueltas;
    }
    assert(p.eof()&&r.eof()&&pares==128567&&vueltas==5162173);
    resuelve(hilos);
}
