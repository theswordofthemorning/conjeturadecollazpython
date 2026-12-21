// Segundo control. Se recorre la distancia al socio hasta el paso 34.
// Después se pegan pares de palabras cortas de pendiente compensada.
// Cada cilindro que se guarda tiene además su testigo numérico exacto.
#define ALTURA_COMO_BIBLIOTECA
#include "directoAltura.cpp"
#include <unordered_map>
#include <utility>

using I=int64_t;
using Grande=__uint128_t;
constexpr int ANCHO=1<<17, CANT=1<<18;
struct Parte {int w; N destino;};
Parte trozos[ANCHO];
N tres[35];

Parte dos(N x) {
    auto a=trozos[x%ANCHO];
    N m=a.destino+tres[a.w]*(x/ANCHO);
    auto b=trozos[m%ANCHO];
    return {a.w+b.w,b.destino+tres[b.w]*(m/ANCHO)};
}
struct Pie {int t,w,f,n; N z;};
unordered_map<I,vector<Pie>> bloques[31];
vector<unsigned> halladas[CANT];
Tabla tabla;
int largo;
N inversa[35];

void arranque() {
    tres[0]=1;
    for (int i=1;i<=34;++i) tres[i]=3*tres[i-1];
    for (int i=0;i<=34;++i) {
        N u=1;
        for (int j=1;j<largo;++j)
            if (((tres[i]*u)>>j)&1) u+=1<<j;
        inversa[i]=u;
    }
    for (N i=0;i<ANCHO;++i) {
        N x=i;
        int w=0;
        for (int j=0;j<17;++j) {
            w+=x%2;
            x=x%2 ? (3*x+1)/2 : x/2;
        }
        trozos[i]={w,x};
    }
    int total=0,antes=0;
    for (int t=0;t<CANT;++t) {
        N x=N(65536)*t+65535;
        auto [w,z]=dos(x);
        if (w<22) continue;
        int v=16,n=2,f=0;
        N u=tres[16]*(t+1)-1;
        for (int j=16;j<34;++j) {
            int i=u%2;
            f=tabla.sucesor(j,v,u%tabla.M,f,i);
            if (f<0) break;
            n=tabla.vecinos[n][i];
            v+=i;
            u=i ? (3*u+1)/2 : u/2;
        }
        if (f<0) continue;
        assert(v==w && z==u);
        ++total;
        bool pareja=false;
        for (int d=1;d<(1<<(34-w));++d) {
            auto y=dos(x-d);
            if (w==y.w && z==y.destino) {
                pareja=true;
                break;
            }
        }
        if (pareja) { ++antes; continue; }
        assert(n!=1);
        for (int e=1;e<=15;e+=2) {
            auto [b,y]=dos(x+1-(1<<e));
            if (abs(b-w)>largo) continue;
            I diferencia=I(y*tres[max(w-b,0)])-I(z*tres[max(b-w,0)]);
            bloques[15+b-w][diferencia].push_back({t,w,f,16*n+e,z});
        }
    }
    assert(total==242164 && antes==128567);
}

struct Cola {int inicio,ultimo; N suma;};
void buscar(int l) {
    vector<vector<Cola>> colas(l+1);
    for (int r=0;r<(1<<l);r++) {
        N z=r;
        int w=0,i=0;
        for (int j=0;j<l;j++) {
            i=z%2;
            w+=i;
            z=i ? (3*z+1)/2 : z/2;
        }
        colas[w].push_back({r,i,(z<<l)-tres[w]*r});
    }
    N vistas=0;
    for (int p=0;p<=l;p++) for (int q=0;q<=l;q++) {
        auto& lista=bloques[15+p-q];
        N mod=tres[min(p,q)];
        // La misma parte constante módulo 3^min(p,q) se reconoce
        // sin invertir un solo paso de las ecuaciones del vecino.
        unordered_map<N,vector<Cola>> segundos;
        for (auto b:colas[q]) segundos[2*(b.suma%mod)+b.ultimo].push_back(b);
        for (const auto& a:colas[p]) {
            auto u=segundos.find(2*(a.suma%mod)+1-a.ultimo);
            if (u==segundos.end()) continue;
            for (const auto& b:u->second) {
                ++vistas;
                I diferencia=(I(a.suma)-I(b.suma))/I(mod);
                auto i=lista.find(diferencia);
                if (i==lista.end()) continue;
                for (auto [t,w,f,n,z]:i->second) {
                    int e=n%16;
                    n/=16;
                    N k=((a.inicio-z)*inversa[w])% (1<<l);
                    int r=a.inicio;
                    z%=tabla.M;
                    for (int j=34;j<34+l;j++) {
                        int bit=r%2;
                        n=tabla.vecinos[n][bit];
                        f=tabla.sucesor(j,w,z,f,bit);
                        if (n==1 || f<0) break;
                        w+=bit;
                        z=tabla.paso(z,bit);
                        r=bit ? (3*r+1)/2 : r/2;
                    }
                    if (n!=1 && f>=0)
                        halladas[t].push_back((l<<20)+(unsigned(k)<<4)+e);
                }
            }
        }
    }
    cerr<<l<<' '<<vistas<<'\n';
}

void testigo(N x,int l,int e) {
    Grande a=x,b=x+1-(1<<e);
    int w=0,v=0;
    for (int j=0;j<l+34;j++) {
        w+=a%2;
        v+=b%2;
        if (j==l+33) assert(a!=b);
        a=a%2 ? (3*a+1)/2 : a/2;
        b=b%2 ? (3*b+1)/2 : b/2;
    }
    assert(w==v && a==b);
}

int main(int argc,char** argv) {
    assert(argc==3);
    largo=stoi(argv[1]);
    assert(1<=largo && largo<=15);
    tabla.cargar(argv[2]);
    assert(tabla.k==10);
    arranque();
    for (int l=1;l<=largo;l++) buscar(l);
    vector<N> salida;
    vector<int> marca(1<<largo,-1);
    for (int t=0;t<CANT;t++) {
        auto& v=halladas[t];
        sort(v.begin(),v.end());
        for (unsigned c:v) {
            int l=c>>20,k=(c>>4)%65536,e=c%16;
            if (marca[k]==t) continue;
            for (int i=k;i<(1<<largo);i+=1<<l) marca[i]=t;
            N x=(N(k)<<34)+N(65536)*t+65535;
            testigo(x,l,e);
            salida.push_back((x<<10)+32*l+e);
        }
    }
    sort(salida.begin(),salida.end());
    for (N c:salida) cout<<c<<'\n';
}
