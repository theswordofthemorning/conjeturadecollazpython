// Segundo cálculo. Las rutas se enumeran por palabras y cada prolongación
// corta se prueba por sus ocho posibilidades. Las cifras usan 32 bits.
#define ALTURA_COMO_BIBLIOTECA
#include "directoAltura.cpp"
#include <set>
#include <map>

constexpr int H=389, TOPE=258, J=68;

bool admisible(const Tabla& t,int w,int z,int f,int r) {
    for (int j=H;j<=H+3;++j) {
        if (f==5 && z%3==2) return false;
        if (j==H+3) return w>t.umbral(t.g[z].directa,j);
        int bit=r%2;
        r/=2;
        f=t.sucesor(j,w,z,f,bit);
        if (f<0) return false;
        w+=bit;
        z=t.paso(z,bit);
    }
    return false;
}

// Para cada extremo que supera el corte se ensaya un prefijo de tres
// bits, seguido de unos y de un tramo que consuma los avisos.
bool despejar(const Tabla& t,int w,int z,int f,int r) {
    for (int j=H;j<=429;++j) {
        if (f==0 && w>=t.limite[j]+14) return true;
        int bit=j<H+3 ? r%2 : int(w<t.limite[j]+14);
        r/=2;
        if (j>=H+3 && t.sucesor(j,w,z,f,bit)<0) bit=1-bit;
        f=t.sucesor(j,w,z,f,bit);
        if (f<0) return false;
        w+=bit;
        z=t.paso(z,bit);
    }
    return false;
}

using Nodo=array<Contador,10>;
using Nivel=vector<Nodo>;

void frontera(const Tabla& t,vector<Nivel>& filas,int hilos) {
    int ancho=t.M/3*2;
    long long casos=0, posibles=0;
    #pragma omp parallel for num_threads(hilos) schedule(dynamic) reduction(+:casos, posibles)
    for (int w=t.limite[H]+1;w<=TOPE;++w) {
        filas[w].resize(ancho);
        for (int z=1;z<t.M;++z) if (z%3)
            for (int f=0;f<10;++f) {
                bool bien=false, testigo=false;
                ++casos;
                for (int r=7;r>=0;--r) {
                    if (!admisible(t,w,z,f,r)) continue;
                    bien=true;
                    if (despejar(t,w,z,f,r)) {
                        testigo=true;
                        break;
                    }
                }
                assert(bien==testigo);
                if (bien) {
                    ++posibles;
                    filas[w][iresto(z)][f].digitos[0]=1;
                }
            }
    }
    cerr<<"Frontera "<<casos<<' '<<posibles<<"\n";
}

// Los hijos de una capa se leen sin modificarla. Los cálculos se
// dividen por pesos y la memoria de cada peso se reutiliza por turnos.
void retroceso(const Tabla& t,vector<Nivel>& filas,int desde,int hasta,int hilos) {
    int ancho=t.M/3*2;
    vector<Nivel> salida(hilos);
    for (auto& a:salida) a.resize(ancho);
    vector<int> par(ancho),impar(ancho);
    for (int z=0;z<t.M;++z) if (z%3) {
        par[iresto(z)]=iresto(t.paso(z,0));
        impar[iresto(z)]=iresto(t.paso(z,1));
    }
    for (int j=desde;j>=hasta;--j) {
        int alto=min(j,TOPE);
        int n=(H-j)/32+1;
        if (alto<TOPE && alto+2<=TOPE) Nivel().swap(filas[alto+2]);
        for (int primero=t.limite[j]+1;primero<=alto;primero+=hilos) {
            int total=min(hilos,alto-primero+1);
            #pragma omp parallel for num_threads(hilos) schedule(static)
            for (int m=0;m<total;++m) {
                int w=primero+m;
                if (salida[m].empty()) salida[m].resize(ancho);
                const Nivel& cero=filas[w];
                const Nivel& uno=filas[min(TOPE,w+1)];
                for (int i=0;i<ancho;++i) {
                    int z=(i/2)*3+1+i%2;
                    auto& nuevo=salida[m][i];
                    for (int f=0;f<10;++f) {
                        int iz=t.sucesor(j,w,z,f,0);
                        int de=t.sucesor(j,w,z,f,1);
                        auto& b=nuevo[f];
                        if (iz<0 && de<0) b={};
                        else if (iz<0) b=uno[impar[i]][de];
                        else if (de<0) b=cero[par[i]][iz];
                        else {
                            b=cero[par[i]][iz];
                            b.sumar(uno[impar[i]][de],n);
                        }
                    }
                }
            }
            for (int i=0;i<total;++i) filas[primero+i].swap(salida[i]);
        }
    }
}

void acumular(Contador& a,const Contador& v,N n) {
    __uint128_t acarreo=0;
    for (int i=0;i<12;++i) {
        acarreo+=__uint128_t(v.digitos[i])*n+a.digitos[i];
        a.digitos[i]=U(acarreo);
        acarreo>>=32;
    }
    assert(!acarreo);
}

struct Cruce {
    int total=0;
    int previas=0;
    vector<Lista> casos;
    Contador cuenta;
};

void repasar(const Tabla& t,const char* ruta,map<int,Cruce>& tabla) {
    ifstream f(ruta);
    N n,m;
    int vistas=0;
    while (f>>n>>m) {
        int r=n&65535;
        Cruce& c=tabla[r];
        c.total++;
        int d=r==65535 ? 2 : 0;
        int a=0,b=0,s=0;
        for (int j=0;j<34;++j) {
            if (j>=16) {
                s=t.sucesor(j,a,n%t.M,s,n%2);
                assert(s>=0);
                d=t.vecinos[d][n%2];
            }
            a+=n%2;
            b+=m%2;
            n=(n>>1)+(n%2)*(n+1);
            m=(m>>1)+(m%2)*(m+1);
        }
        assert(n==m && a==b);
        if (d==1) ++c.previas;
        else c.casos.push_back({a,int(n%t.M),s,d,1});
        ++vistas;
    }
    assert(vistas==433896 && f.eof());
}

#ifndef CIERRE_COMO_BIBLIOTECA
int main(int argc,char** argv) {
    assert(argc==6);
    int hilos=stoi(argv[1]);
    assert(hilos>=1 && hilos<=12);
    Tabla t;
    t.cargar(argv[2]);
    assert(t.k==10);
    vector<Nivel> filas(TOPE+1);
    frontera(t,filas,hilos);
    retroceso(t,filas,H-1,J,hilos);

    Contador conVecino;
    for (auto [w,z,f,n,v]:inicio(t,J)) {
        assert(!n);
        acumular(conVecino,filas[w][iresto(z)][f],v);
    }
    cerr<<"Vivos en 65535 "<<conVecino.decimal()<<"\n";
    map<int,Cruce> tabla;
    repasar(t,argv[4],tabla);
    auto& altos=tabla.at(65535);
    for (auto [w,z,f,n,v]:tramos(t,J,move(altos.casos),34)) {
        assert(!n);
        acumular(altos.cuenta,filas[w][iresto(z)][f],v);
    }
    retroceso(t,filas,J-1,34,hilos);
    ofstream informe(argv[5]);
    informe<<"binario,coincidencias,previas34,nuevas\n";
    for (auto& [r,c]:tabla) {
        if (r!=65535) for (auto [w,z,f,n,v]:c.casos) {
            assert(!n && v==1);
            c.cuenta.sumar(filas[w][iresto(z)][f],12);
        }
        informe<<r<<','<<c.total<<','<<c.previas<<','<<c.cuenta.decimal()<<'\n';
    }
    assert(informe);
    retroceso(t,filas,33,16,hilos);

    ifstream fichero(argv[3]);
    set<int> clases;
    string linea;
    while (getline(fichero,linea)) clases.insert(stoi(linea)&65535);
    assert(clases.size()==1360);
    cout<<"binario,peso,resto,restantes\n";
    for (int x:clases) {
        int y=x+65536,w=0;
        for (int i=0;i<16;++i) {
            w+=y&1;
            y=(y>>1)+(y&1)*(y+1);
        }
        int z=y%t.M;
        assert(11<=w && w<=16 && z%3);
        auto n=w<16 ? filas[w][iresto(z)][0] : conVecino;
        cout<<x<<','<<w<<','<<z<<','<<n.decimal()<<'\n';
    }
}
#endif
