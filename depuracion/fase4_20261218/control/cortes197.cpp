// Intervalos de los cortes en 246+p impares. Eliminación por la paridad
// de la diferencia, sin representar x, V ni las potencias de 388 bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using Ancho=__uint128_t;
using Tipo=std::uint64_t;
using Num=std::int64_t;

struct Padre {
    Tipo r,bits;
    int e,m;
    vector<int> cuenta;
    int rapido=0;
    vector<pair<int,Num>> cifras{};
};

array<Ancho,78> potencia;

Ancho mitad(Ancho n, int q) {
    return q<0 ? n>>(-q) : n<<q;
}

bool lleva(Ancho d, int a, int plazo) {
    while (a>0 && plazo>=334) {
        if (d&1) {
            --a;
            if (d<=potencia[a]) return false;
            d-=potencia[a];
        }
        d/=2;
        --plazo;
    }
    if (plazo<334) return false;
    while (!(d&1) && plazo>=334) {
        d/=2;
        --plazo;
    }
    if (plazo<334) return false;
    int k=197;
    while (plazo--) {
        if (d&1) {
            assert((d>>126)==0);
            d=3*d-1;
            --k;
        }
        d/=2;
        if (k>plazo || k<0 || (d<=2 && plazo)) return false;
    }
    return d==2 && k==0;
}

int rutas(Ancho A, Tipo r, int p, int q, vector<pair<int,Num>>& cifras, bool guarda) {
    assert(p>=-8 && p<=9 && q>=-13 && q<24 && q>=p-5);
    Ancho base=potencia[49+p], v=mitad(A,q);
    assert(mitad(v,-q)==A);
    Ancho ancho=(base<<(5+q-p))+mitad(2*potencia[49],q);
    assert(v/base<(Ancho(1)<<62));
    Num fin=Num((v-1)/base);
    Num inicio=v>=ancho ? Num((v-ancho)/base) : -Num((ancho-v)/base)-1;
    int n=0;
    for (Num z=(inicio|1); z<=fin; z+=2) {
        if (p==0 && q==0 && z>=Num(r)) continue;
        Ancho d=z>=0 ? v-base*z : v+base*Tipo(-z);
        if (lleva(d,49+p,388+q)) {
            ++n;
            if (guarda) cifras.emplace_back(q,z);
        }
    }
    return n;
}

void evaluar(Padre& f, int B, int Q) {
    int l=191-f.e;
    Ancho A=0;
    for (int i=0; i<l; i++) {
        if ((f.bits>>i)&1) A=3*A+(Ancho(1)<<i);
    }
    A+=(Ancho(f.m)<<l)+potencia[49]*f.r;
    assert((A&65535)==0 && (A>>(128-Q))==0);
    for (int p=-8; p<=B; p++) {
        for (int q=p-5; q<Q; q++) {
            bool antes=q<0 ? potencia[49]<=(potencia[49+p]<<(-q)) :
                (potencia[49]<<q)<=potencia[49+p];
            if (p<B && !antes) break;
            int n=rutas(A,f.r,p,q,f.cifras,!antes);
            if (antes && n) {
                f.rapido=388+q;
                return;
            }
            if (!antes) f.cuenta[q]=n;
        }
    }
}

int main(int argc, char** argv) {
    if (argc!=6) return 2;
    ofstream detalle(argv[5]);
    ifstream marcas(argv[1]), tablas(argv[2]);
    int B=stoi(argv[3]), Q=stoi(argv[4]);
    assert(2<=B && B<=7 && Q>0 && Q<=18);
    potencia[0]=1;
    for (int i=1; i<=77; i++) potencia[i]=3*potencia[i-1];
    assert((Ancho(1)<<Q)>potencia[B]);
    string linea;
    getline(marcas,linea);
    vector<pair<int,int>> indice;
    char coma;
    int e,m;
    while (marcas>>e>>coma>>m) indice.emplace_back(e,m);
    getline(tablas,linea);
    vector<Padre> lista;
    while (getline(tablas,linea)) {
        replace(linea.begin(),linea.end(),',',' ');
        istringstream leer(linea);
        vector<Tipo> fila;
        Tipo x;
        while (leer>>x) fila.push_back(x);
        assert(fila.size()>=3);
        bool existe=false;
        for (auto [pares,n]:indice) {
            if (int(fila.back())==n) {
                lista.push_back({fila[0],fila[fila.size()-2],pares,n,vector<int>(Q)});
                existe=true;
                break;
            }
        }
        assert(existe);
    }
    #pragma omp parallel for schedule(dynamic,16)
    for (size_t i=0; i<lista.size(); i++) evaluar(lista[i],B,Q);
    cout<<"r,antes";
    for (int i=0; i<Q; i++) if ((1<<i)>int(potencia[B])) cout<<",q"<<i;
    cout<<'\n';
    for (const auto& f:lista) {
        for (auto [q,z]:f.cifras) detalle<<f.r<<' '<<q<<' '<<z<<'\n';
        cout<<f.r<<','<<f.rapido;
        for (int i=0; i<Q; i++) if ((1<<i)>int(potencia[B])) cout<<','<<f.cuenta[i];
        cout<<'\n';
    }
    if (!detalle) return 1;
}
