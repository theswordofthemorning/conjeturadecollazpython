// Codex B sobre corteVecino.cpp de Astra, F4-255.
// El seguimiento termina en el paso que consume el impar número 69.
// La fila en ese peso ya usa once cifras y se carga por fecha.
// Distribuir las cuentas netas de la cabecera 65535 por prefijos
// y por el signo que aparece a partir del propio corte.
// A: propagar el número de continuaciones que no han sido retiradas.
// B: propagar por separado el número de las que pierde el vecino.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"

namespace CodexBRetorno {
using namespace PalabrasSigno;
using Entero=__uint128_t;
constexpr int m=59049,n=39366;
using Triple=array<Contador,3>;
Tabla tabla;
int corte;
constexpr int ultimo=107;
int estados;
vector<array<int,2>> vecino;
vector<int> capas[ultimo+2];
ifstream frontera;
vector<int> indice;
vector<N> retiros[50];
vector<Triple> prefijos,retirar;
vector<Triple> datos;

int piso(int j) {return 4961*j/7863+1;}
int clave(int j,int w,int z,int v) {
    assert(w>=piso(j)&&w<=j&&v>=2&&v<estados+2&&z%3);
    return ((w-piso(j))*n+iresto(z))*estados+v-2;
}
struct EstadoCorte {
    int w,z,v;
    EstadoCorte(int j,int k) {
        w=piso(j)+(k/estados)/n;
        int i=k/estados%n;
        z=i/2*3+i%2+1;
        v=k%estados+2;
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

void leerVecino(const char* nombre) {
    ifstream f(nombre);
    f>>estados;
    estados-=2;
    assert(f&&estados>=90&&estados<=1500);
    vecino.resize(estados+2);
    vector<array<long long,3>> filas(estados+2);
    for(int i=0;i<estados+2;++i) {
        auto& [p,q,d]=filas[i];
        f>>p>>q>>d>>vecino[i][0]>>vecino[i][1];
        assert(f&&p>0&&q>0&&p%2&&q%2&&p<=2187&&q<=2187&&abs(d)<=50000);
        for(int b:{0,1}) {
            assert(0<=vecino[i][b]&&vecino[i][b]<estados+2);
            if(i<92&&tabla.vecinos[i][b])assert(vecino[i][b]==tabla.vecinos[i][b]);
        }
    }
    assert((vecino[0]==array<int,2>{0,0}));
    assert((filas[1]==array<long long,3>{1,1,0}));
    assert((filas[2]==array<long long,3>{1,3,-2}));
    for(int k=1;k<estados+2;++k)for(int i:{0,1}) {
        int h=vecino[k][i];
        if(!h)continue;
        auto [p,q,d]=filas[k];
        auto [a,b,c]=filas[h];
        int t=(i+d%2+2)%2;
        assert(b*(1+2*t)*p==q*a*(1+2*i));
        assert(b*((1+2*t)*d+q*t)==q*(a*i+2*c));
    }
}

void cargarFila(int fecha) {
    assert(69<=fecha&&fecha<=108);
    auto& fila=valores[69];
    if(!fila.n)fila.reservar(69);
    assert(fila.n==118098&&fila.d==11);
    vector<Contador> linea(fila.n*3);
    frontera.read(reinterpret_cast<char*>(linea.data()),linea.size()*48);
    assert(frontera&&sizeof(Contador)==48);
    for(int i=0;i<fila.n;++i)for(int b=0;b<3;++b) {
        const auto& a=linea[i*3+b].digitos;
        assert(a[11]==0);
        copy_n(a.data(),11,fila.posicion(i,b));
    }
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
    for(int j=16;j<ultimo;++j) {
        auto& b=capas[j+1];
        b.reserve(2*capas[j].size());
        for(int k:capas[j]) {
            EstadoCorte s(j,k);
            for(int i:{0,1}) {
                int v=vecino[s.v][i];
                if(s.w+i<69&&v>1&&cambiar(j,s.w,s.z,i,0)>=0) {
                    int z=tabla.paso(s.z,i);
                    b.push_back(clave(j+1,s.w+i,z,v));
                }
            }
        }
        sort(b.begin(),b.end());
        b.erase(unique(b.begin(),b.end()),b.end());
        b.shrink_to_fit();
        if((j+1)%10==0)cerr<<"Capa "<<j+1<<" tiene "<<b.size()<<" posiciones\n";
    }
    indice.resize((68-piso(68)+1)*n*estados);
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
            int u=vecino[v][b],r=proximo(z,w,b);
#ifdef CONTRASTE
            if(!u||(w+b==69&&u!=1))continue;
#else
            if(u==1)continue;
#endif
            for(int f=0;f<3;++f) {
                int g=cambiar(j,w,z,b,f);
                if(g<0)continue;
                auto& c=nuevos[i][f];
                if(u<=1 || w+b==69)c.sumar(leer(w+b,r,g),12);
                else c.sumar(valor(j+1,w+b,r,u,g),12);
            }
        }
    }
    datos.swap(nuevos);
    vector<Triple>().swap(nuevos);
    vector<int>().swap(capas[j+1]);
    for(int i=0;i<int(capas[j].size());++i)indice[capas[j][i]]=i;
    for(int w=piso(j);w<=min(j,68);++w)volver(j,w,hilos);
    if(j==68) {
        ofstream test("control68",ios::binary);
        for(int w=43;w<=68;++w)for(int r=1;r<m;++r)if(r%3)
            for(int b=0;b<3;++b) {
                auto c=leer(w,r,b);
                test.write(reinterpret_cast<const char*>(c.digitos.data()),48);
            }
        test.close();
        assert(test&&frontera.peek()==char_traits<char>::eof());
    }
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
        v=vecino[v][b];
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
    for(int j=ultimo;j>=corte;--j) {
        if(j>=68)cargarFila(j+1);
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
    using namespace CodexBRetorno;
    assert(argc==8);
    int hilos=stoi(argv[1]);
    corte=stoi(argv[2]);
    assert(1<=hilos&&hilos<=12&&corte>=16&&corte<=34);
    tabla.cargar(argv[3]);
    preparar(13);
    leerVecino(argv[7]);
    frontera.open(argv[4],ios::binary);
    assert(frontera);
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
