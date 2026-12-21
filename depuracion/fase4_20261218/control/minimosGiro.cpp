// Todos los cambios de mínimo de F4-59 en orden de t. Se generan una
// sola vez las listas de admisión para las once condiciones iniciales.
// En cada padre el orden de cada lista se obtiene por una rotación.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
#include <omp.h>

using namespace std;
using N=uint64_t;
using A=__uint128_t;
constexpr int D=20, M=1<<D, L=11, B=1<<L, LIMITE=389;
constexpr N MODULO=589824;
struct Padre {N r,z,factor; int w,a;};
struct Marca {N t; int fin;};
struct Letra {unsigned incremento, termino, factor;};
struct Prefijo {unsigned u, efecto;};
struct Serie {vector<Marca> datos; N cortos=0,largos=0;};
N tres[21];
array<Letra,B> bloque;
unsigned char nivel[LIMITE/L+1][B];

int umbral(int j) {return 4961*j/7863+1;}

// Un fracaso se fecha al consumir el bit. En el corte se acepta
// cualquier petición de signo todavía no resuelta.
int exacto(N r,N t,int fin) {
    A x=r+MODULO*t;
    int w=0;
    bool pide=false;
    for (int j=0;j<fin;j++) {
        int bit=x%2;
        if (j>=16) {
            pide=pide || w==umbral(j);
            if (x%3==1) {
                if (pide && !bit) return j+1;
                pide=false;
            }
            if (w+bit<umbral(j+1)) return j+1;
        }
        w+=bit;
        if (bit) {
            assert(x<=(~A(0)-1)/3);
            x=3*x+1;
        }
        x/=2;
    }
    return fin+1;
}

void preparar() {
    tres[0]=1;
    for (int i=1;i<=20;i++) tres[i]=3*tres[i-1];
    for (int i=0;i<B;i++) {
        unsigned z=i,w=0;
        array<int,L+1> pesos{};
        for (int h=1;h<=L;h++) {
            w+=z&1;
            z=(z>>1)+(z&1)*(z+1);
            pesos[h]=w;
        }
        bloque[i]={w,z,unsigned(tres[w])};
        int k=0;
        for (int j=16+D;j+L<=LIMITE;j+=L) {
            int piso=0;
            for (int h=1;h<=L;h++) piso=max(piso,umbral(j+h)-pesos[h]);
            assert(piso<=255);
            nivel[k++][i]=piso;
        }
    }
}

Padre iniciar(N r) {
    N z=r;
    int w=0;
    for (int j=0;j<16;j++) {
        w+=z%2;
        z=z%2 ? (3*z+1)/2 : z/2;
    }
    assert(r>1 && r<MODULO && 11<=w && w<=16 && z%3);
    return {r,z,tres[w+2],w,int(z%3)};
}

// En u sólo se almacenan los veinte bits de la entrada en 16.
// El resto módulo tres se calcula por separado a partir del grupo.
vector<Prefijo> giro(int w,int a) {
    vector<Prefijo> v;
    for (int u=0;u<M;u++) {
        N x=tres[w+2]*u%M;
        int p=0,b=a,j=16;
        bool pide=false;
        for (;j<16+D;j++) {
            bool bit=x%2;
            pide=pide || w+p==umbral(j);
            if ((!bit && b==1 && pide) || w+p+bit<umbral(j+1)) break;
            pide=pide && b==2;
            b=bit ? 2 : 3-b;
            p+=bit;
            x=bit ? (3*x+1)/2 : x/2;
        }
        if (j==16+D) {
            assert(x<tres[p] && x<(N(1)<<32));
            v.push_back({unsigned(32*u+p),unsigned(x)});
        }
    }
    return v;
}

// El primer rechazo por peso en cualquier punto de un bloque basta
// para descartar el candidato. Una rama dudosa se remite a exacto().
bool posible(A inicio,int w,int corte) {
    if (inicio>=(N(1)<<57)) return true;
    N x=N(inicio);
    for (int k=0; k<corte;k++) {
        int i=x&(B-1);
        if (w<nivel[k][i]) return false;
        const auto& e=bloque[i];
        w+=e.incremento;
        x=(x>>L)*e.factor+e.termino;
        // (3/2)^11 < 87. La entrada en la operación cabe en 57 bits.
        if (x>=(N(1)<<57)) return true;
    }
    return true;
}

Serie buscar(Padre p,const vector<Prefijo>& v,int H,N tope) {
    Serie s;
    int record=0,corte=0;
    auto revisar=[&](N t) {
        int actual=exacto(p.r,t,H);
        ++s.largos;
        if (actual>record) {
            record=actual;
            s.datos.push_back({t,record});
            corte=(record-16-D)/L;
        }
    };
    N primer=0;
    while (record<=16+D && primer<tope) revisar(primer++);
    if (record>H) return s;
    N inversa=1;
    for (int i=0;i<5;i++) inversa*=2-p.factor*inversa;
    N origen=(p.z*inversa)%M;
    assert(p.factor*origen%M==p.z%M);
    auto pos=lower_bound(v.begin(),v.end(),origen,
                         [](Prefijo a,N i){return (a.u>>5)<i;});
    // La diferencia intermedia se toma módulo 2^64. El resultado
    // p.z + p.factor*t cabe porque t<2^35 y p.factor<=3^18.
    for (N base=primer/M*M;base<tope;base+=M) {
        for (int mitad=0;mitad<=1;mitad++) {
            N b=base+M*mitad-origen;
            N inicial=p.z+p.factor*b;
            auto fin=mitad ? pos : v.end();
            for (auto it=mitad ? v.begin() : pos;it!=fin;++it) {
                N u=it->u>>5;
                N t=b+u;
                if (t<primer || t>=tope) continue;
                ++s.cortos;
                int k=it->u&31;
                A y=A((inicial+p.factor*u)>>D)*tres[k]+it->efecto;
                if (!posible(y,p.w+k,corte)) continue;
                revisar(t);
                if (record>H) return s;
            }
        }
    }
    return s;
}

#ifndef EXPORTAR_MINIMOS
int main(int argc,char** argv) {
    if (argc!=5) {cerr<<"Uso: minimosGiro archivo_padres fecha bits_maximos hilos\n"; return 2;}
    int H=stoi(argv[2]),bits=stoi(argv[3]),hilos=stoi(argv[4]);
    assert(H>=16+D && H<=LIMITE && bits<=35 && bits>=1 && hilos>=1 && hilos<=12);
    preparar();
    map<pair<int,int>,vector<Padre>> datos;
    ifstream f(argv[1]);
    assert(f);
    N r;
    string resto;
    while (f>>r) {
        getline(f,resto);
        auto p=iniciar(r);
        datos[{p.w,p.a}].push_back(p);
    }
    assert(f.eof() && !datos.empty());
    map<N,vector<Marca>> todo;
    N cortos=0,largos=0,total=0;
    bool completo=true;
    double inicio=omp_get_wtime();
    for (auto& [tipo,padres]:datos) {
        auto [w,a]=tipo;
        auto lista=giro(w,a);
        vector<Serie> series(padres.size());
        #pragma omp parallel for schedule(dynamic) num_threads(hilos)
        for (int i=0;i<int(padres.size());i++)
            series[i]=buscar(padres[i],lista,H,N(1)<<bits);
        for (int i=0;i<int(padres.size());i++) {
            N r=padres[i].r;
            auto& serie=series[i];
            assert(!todo.count(r) && !serie.datos.empty());
            todo[r]=move(serie.datos);
            if (todo[r].back().fin<=H) {
                cerr<<"Cota insuficiente "<<r<<'\n';
                completo=false;
            }
            total+=todo[r].back().t+1;
            cortos+=serie.cortos;
            largos+=serie.largos;
        }
        cerr<<w<<' '<<a<<" padres "<<padres.size()<<" giros "<<lista.size()
            <<" segundos "<<omp_get_wtime()-inicio<<'\n';
    }
    if (!completo) return 1;
    cerr<<"Rangos "<<total<<" giros admitidos "<<cortos<<" directos "<<largos<<'\n';
    cout<<"padre,t,rechazo_acotado\n";
    for (const auto& [r,filas]:todo)
        for (const auto& a:filas) cout<<r<<','<<a.t<<','<<a.fin<<'\n';
}
#endif
