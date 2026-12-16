#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Entero = uint32_t;
using Largo = uint64_t;

// Para el nivel 20 ahorrar dos bytes por fila entre los dos vectores.
struct TresBytes {
    uint8_t lo, medio, alto;
    TresBytes(Entero x=0):lo(x),medio(x>>8),alto(x>>16) {}
    operator Entero() const { return lo | (Entero(medio)<<8) | (Entero(alto)<<16); }
};
static_assert(sizeof(TresBytes)==3);

// m=3j+2. La tabla auxiliar toma el mínimo de los tres levantamientos.
template<class Celda> int iterar(int argc, char** argv) {
    if (argc!=8) throw invalid_argument("k A B C rondas semilla salida");
    int k=stoi(argv[1]);
    Largo a=stoull(argv[2]), b=stoull(argv[3]), c=stoull(argv[4]);
    int rondas=stoi(argv[5]);
    Largo semilla=stoull(argv[6]);
    if (k<2 || k>20 || !semilla || semilla>UINT32_MAX || rondas<1 ||
        a>1ULL<<24 || b>1ULL<<24 || c>2ULL<<24) throw invalid_argument("parámetros");
    size_t n=1;
    for (int i=1;i<k;++i) n*=3;
    size_t l=n/3;
    const Largo tope=(1ULL<<(8*sizeof(Celda)))-1;
    if (semilla>tope) throw overflow_error("semilla");
    vector<Celda> v(n, Entero(semilla)), w(n);
    vector<Entero> z(l);
    for (int paso=1;paso<=rondas;++paso) {
        for (size_t j=0;j<l;++j) z[j]=min({v[j],v[j+l],v[j+2*l]});
        Largo techo=0;
        size_t u=0, r=0, t=1%l;
        for (size_t j=0;j<l;++j) {
            Largo d=(a*v[(u+2)%n]+b*z[r])>>24;
            Largo e=(a*v[(u+6)%n])>>24;
            Largo f=(a*v[(u+10)%n]+c*z[t])>>24;
            techo=max({techo,d,e,f});
            // El techo afecta sólo la búsqueda. Una fila recortada todavía
            // sirve si su nuevo valor domina el antiguo.
            w[3*j]=min(d,tope); w[3*j+1]=min(e,tope); w[3*j+2]=min(f,tope);
            u+=12; if (u>=n) u%=n;
            r+=4; if (r>=l) r%=l;
            t+=2; if (t>=l) t%=l;
        }
        if (!(paso%10) || paso==rondas) {
            int64_t margen=INT64_MAX;
            Entero piso=UINT32_MAX;
            for (size_t j=0;j<n;++j) {
                margen=min(margen,int64_t(w[j])-v[j]);
                piso=min(piso,Entero(v[j]));
            }
            cout<<paso<<" mínimo anterior "<<piso<<" máximo antes de recortar "<<techo<<" margen "<<margen<<endl;
            if (paso==rondas && (margen<0 || !piso)) return 1;
        }
        if (paso!=rondas) v.swap(w);
    }
    ofstream fichero(argv[7], ios::binary);
    for (size_t i=0;i<n;i+=l) {
        for (size_t j=0;j<l;++j) z[j]=v[i+j];
        fichero.write(reinterpret_cast<const char*>(z.data()), l*sizeof(Entero));
    }
    fichero.close();
    if (!fichero) throw runtime_error("escritura");
    return 0;
}

int main(int argc, char** argv) {
    if (argc>1 && stoi(argv[1])==20) return iterar<TresBytes>(argc,argv);
    return iterar<Entero>(argc,argv);
}
