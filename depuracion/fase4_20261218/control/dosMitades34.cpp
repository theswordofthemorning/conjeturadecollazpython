// Segunda vía para las citas de peso idéntico. Un par de palabras de 17
// bits da un origen y un destino directamente, sin invertir la cola.
#define ALTURA_COMO_BIBLIOTECA
#include "directoAltura.cpp"
#include <set>
#include <utility>

constexpr N MOD=1<<17, MAXIMO=N(1)<<34;
struct Tramo { int w; N z; };
array<N,35> pot;
array<Tramo,MOD> mitad;
array<vector<int>,18> bloque;
array<N,18> inv;

void preparar() {
    pot[0]=1;
    for (int i=1;i<=34;++i) pot[i]=3*pot[i-1];
    for (int w=0;w<18;++w) {
        for (N i=1;i<MOD;i+=2) if (pot[w]*i%MOD==1) inv[w]=i;
        assert(inv[w]);
    }
    for (int x=0;x<int(MOD);++x) {
        N z=x;
        int w=0;
        for (int j=0;j<17;++j) {
            w+=z%2;
            z=(z%2?3*z+1:z)/2;
        }
        mitad[x]={w,z};
        bloque[w].push_back(x);
    }
}

Tramo recorrido(N x) {
    auto [i,z]=mitad[x%MOD];
    N a=z+pot[i]*(x/MOD);
    auto [p,y]=mitad[a%MOD];
    return {i+p,y+pot[p]*(a/MOD)};
}

bool supera(const Tabla& t,N x) {
    int w=0;
    for (int i=0;i<16;++i) {
        w+=x%2;
        x=(x%2?3*x+1:x)/2;
    }
    int f=0;
    for (int i=16;i<34;++i) {
        int bit=x%2;
        f=t.sucesor(i,w,x%t.M,f,bit);
        if (f<0) return false;
        w+=bit;
        x=(bit?3*x+1:x)/2;
    }
    return true;
}

struct Celda { N destino=0, minimo=MAXIMO; };

// Una tabla por peso. Se conservan todos los bits de cada destino.
struct Primeros {
    vector<Celda> a;
    N mascara;
    explicit Primeros(const vector<N>& origenes) {
        N tam=2;
        while (tam<2*origenes.size()) tam*=2;
        mascara=tam-1;
        a.resize(tam);
        for (N x:origenes) {
            N z=recorrido(x).z;
            assert(z);
            auto& c=a[lugar(z)];
            c.destino=z;
        }
    }
    N lugar(N z) const {
        N i=(z^(z>>21))&mascara;
        while (a[i].destino && a[i].destino!=z) i=(i+1)&mascara;
        return i;
    }
    void asociar(N x,N z) {
        auto& c=a[lugar(z)];
        if (c.destino) c.minimo=min(c.minimo,x);
    }
};

int main(int argc,char** argv) {
    assert(argc==4);
    Tabla t;
    t.cargar(argv[1]);
    assert(t.k==10);
    ifstream padres(argv[2]);
    string linea;
    set<int> bases;
    while (getline(padres,linea)) bases.insert(stoi(linea)&65535);
    assert(bases.size()==1360);
    preparar();
    array<vector<N>,35> objetivos;
    N total=0;
    for (int r:bases) for (N x=r;x<MAXIMO;x+=65536) {
        int w=recorrido(x).w;
        if (w>=22 && supera(t,x)) {
            objetivos[w].push_back(x);
            total++;
        }
    }
    assert(total==85906436);
    cerr<<"Prefijos examinados "<<total<<'\n';

    vector<pair<N,N>> pares;
    N vistos=0;
    for (int w=22;w<=34;++w) {
        Primeros tabla(objetivos[w]);
        for (int i=w-17;i<=17;++i) {
            int p=w-i;
            for (N r:bloque[i]) {
                N z=mitad[r].z;
                for (N b:bloque[p]) {
                    N u=((b+MOD-z%MOD)*inv[i])%MOD;
                    N v=(z+pot[i]*u)/MOD;
                    N x=r+u*MOD;
                    N y=mitad[b].z+pot[p]*v;
                    tabla.asociar(x,y);
                    ++vistos;
                }
            }
        }
        for (N x:objetivos[w]) {
            N z=recorrido(x).z;
            N y=tabla.a[tabla.lugar(z)].minimo;
            assert(y>0 && y<=x);
            if (y<x) {
                auto a=recorrido(y);
                assert(a.z==z && a.w==w);
                pares.emplace_back(x,y);
            }
        }
        vector<N>().swap(objetivos[w]);
        cerr<<w<<' '<<vistos<<" recorridos\n";
    }
    assert(vistos==1043243132);
    sort(pares.begin(),pares.end(),[](auto a,auto b) {
        if ((a.first&65535)!=(b.first&65535)) return (a.first&65535)<(b.first&65535);
        return a.first<b.first;
    });
    ofstream salida(argv[3]);
    for (auto [x,y]:pares) salida<<x<<' '<<y<<'\n';
    assert(salida);
    cout<<total<<' '<<pares.size()<<'\n';
}
