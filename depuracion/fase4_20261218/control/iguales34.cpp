// Buscar TODOS los prefijos que se eliminan por una cita en el
// mismo paso 34 con el mismo peso. Para cada uno, conservar el
// menor socio. Se recorren sólo los prefijos vivos justo antes de 34.
#define ALTURA_COMO_BIBLIOTECA
#include "alturaVecino.cpp"
#include <fstream>
#include <set>
#include <utility>

constexpr int INICIO=16, FIN=34, PREFIJO=24, L=10, M=59049;
array<N,FIN+1> potencia;
using Par=pair<N,N>;

struct Sitio {
    N valor;
    int w;
    explicit Sitio(N x) : valor(x), w(0) {}
    void avanzar() {
        if (valor%2) { valor=3*valor+1; ++w; }
        valor/=2;
    }
};

// Tabla exacta. La función que reparte las claves entre celdas no
// decide igualdades. Se comparan los destinos completos.
struct FilaMin {
    vector<N> tabla;
    int bits=0;
    void crear(N cantidad) {
        while ((N(1)<<bits)<2*cantidad) ++bits;
        tabla.resize(N(1)<<bits);
    }
    N buscar(N z) const {
        assert(bits>0);
        N i=(z*11400714819323198485ULL)>>(64-bits);
        while (tabla[i] && (tabla[i]>>PREFIJO)!=z) i=(i+1)&(tabla.size()-1);
        return i;
    }
    void apuntar(N z,N u) {
        assert(u && u<(1<<PREFIJO) && (z>>(64-PREFIJO))==0);
        N& celda=tabla[buscar(z)];
        if (!celda) celda=(z<<PREFIJO)+u;
    }
    N primero(N z) const {
        return tabla[buscar(z)]% (1<<PREFIJO);
    }
};

array<FilaMin,PREFIJO+1> porPeso;
struct Final {int peso,origen,valor;};
vector<vector<Final>> colas(M);
vector<Prueba> g;

void construir() {
    potencia[0]=1;
    for (int i=1;i<=FIN;++i) potencia[i]=3*potencia[i-1];
    for (int i=0;i<20;++i) tres[i]=potencia[i];
    g=estados(L);
    N cantidad=1;
    for (int k=0;k<=PREFIJO;++k) {
        if (k>=12) porPeso[k].crear(cantidad);
        cantidad=cantidad*(PREFIJO-k)/(k+1);
    }
    vector<Sitio> mitad;
    for (int r=0;r<4096;++r) {
        Sitio t(r);
        for (int j=0;j<12;++j) t.avanzar();
        mitad.push_back(t);
    }
    for (N r=0;r<(1<<PREFIJO);++r) {
        auto u=mitad[r%4096];
        u.valor+=potencia[u.w]*(r/4096);
        auto v=mitad[u.valor%4096];
        int w=u.w+v.w;
        if (w>=12) {
            N z=v.valor+potencia[v.w]*(u.valor/4096);
            assert(z<potencia[w]);
            porPeso[w].apuntar(z,r);
        }
    }
    for (int b=0;b<(1<<L);++b) {
        Sitio t(b);
        for (int j=0;j<L;++j) t.avanzar();
        assert(t.valor<potencia[t.w]);
        for (N r=t.valor;r<M;r+=potencia[t.w])
            colas[r].push_back({t.w,b,int(t.valor)});
    }
}

// Antes de los últimos diez pasos, el socio tiene que alcanzar
// exactamente uno de estos enteros y acumular los demás impares.
N menor(int w,N z) {
    N y=N(1)<<FIN;
    for (auto [p,b,t]:colas[z%M]) {
        int i=w-p;
        if (i>PREFIJO) continue;
        assert(i>=12);
        N m=b+(((z-t)/potencia[p])<<L);
        N q=m/potencia[i];
        if (q>=(y>>PREFIJO)+1) continue;
        N u=porPeso[i].primero(m%potencia[i]);
        if (u) y=min(y,(q<<PREFIJO)+u);
    }
    return y;
}

void recorrer(N x,N z,int w,int j,int f,int m,vector<Par>& cae,N& cuenta) {
    if (j==FIN) {
        assert(x<(N(1)<<FIN) && w>=22 && z<potencia[w]);
        ++cuenta;
        N y=menor(w,z);
        assert(y && y<=x);
        if (y<x) {
            assert(x-y<(N(1)<<(FIN-w)));
            cae.emplace_back(x,y);
        }
        return;
    }
    int r=z%M;
    auto b=bordes(j,g[r]);
    if (w<=b.corte) return;
    bool exige=f || w==suelo(j)+1;
    int pos=exige && r%3==2;
    for (int i=0;i<2;++i) {
        N a=x+(N(i)<<j);
        N u=z+i*potencia[w];
        if (u%2) {
            int h=b.avisos(w)|(m<3 ? m : 0);
            if (w>b.uno && m!=4 && h!=3) recorrer(a,(3*u+1)/2,w+1,j+1,pos,h,cae,cuenta);
        } else if (w>suelo(j+1) && (!exige || pos) && m!=3) {
            recorrer(a,u/2,w,j+1,pos,m==1 ? 3 : m==2 ? 4 : 0,cae,cuenta);
        }
    }
}

#ifndef CIERRE_COMO_BIBLIOTECA
int main(int argc,char** argv) {
    assert(argc==4);
    int hilos=stoi(argv[1]);
    assert(hilos>0 && hilos<=12);
    ifstream f(argv[2]);
    set<int> distintos;
    string linea;
    while (getline(f,linea)) distintos.insert(stoi(linea)%65536);
    assert(distintos.size()==1360);
    vector<int> bases(distintos.begin(),distintos.end());
    vector<vector<Par>> parejas(bases.size());
    construir();
    N total=0;
    #pragma omp parallel for schedule(dynamic) num_threads(hilos) reduction(+:total)
    for (int i=0;i<int(bases.size());++i) {
        N x=bases[i];
        Sitio t(x);
        for (int j=0;j<INICIO;++j) t.avanzar();
        recorrer(x,t.valor,t.w,INICIO,0,0,parejas[i],total);
        sort(parejas[i].begin(),parejas[i].end());
    }
    assert(total==85906436);
    ofstream salida(argv[3]);
    N n=0;
    for (const auto& fila:parejas) {
        n+=fila.size();
        for (auto [x,y]:fila) salida<<x<<' '<<y<<'\n';
    }
    assert(salida);
    cout<<total<<' '<<n<<'\n';
}
#endif
