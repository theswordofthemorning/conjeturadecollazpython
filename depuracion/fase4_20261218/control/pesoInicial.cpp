// Cálculo independiente desde per30.csv, sin ciclos de coma flotante.
// Agrupa los 12 pesos iniciales por su umbral sobre la misma continuación.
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
using U=uint64_t;
using Amplio=unsigned __int128;
constexpr int F=46, I=30, L=25, D=13;
U tres[31]={1};
struct Rango {int a,l;};
struct Fino {U c; uint8_t d,k;};

struct Precios {
    int maximo, denso, ultimo=0;
    vector<uint8_t> tabla[D+1];
    vector<vector<Fino>> extras;
    uint8_t orden[L+1][L+1]{};
    int umbral[F+1][256]{};
    U guardados=0;

    // Palabra de visitante con a impares, l pasos y destino c mod 3^a.
    void generar(int a,int l,U c) {
        uint8_t k=orden[a][l];
        if (a<=denso) {
            tabla[a][c]=max(tabla[a][c],k);
        } else {
            extras[c%tres[D]].push_back({c,uint8_t(a),k});
        }
        if (l==L) return;
        if (a<maximo) {
            U x=3*c+1;
            generar(a+1,l+1,(x+(x%2)*tres[a+1])/2);
        }
        if (tres[a]>=(U(2)<<l)) generar(a,l+1,(c+(c%2)*tres[a])/2);
    }

    explicit Precios(int tope):maximo(tope+1),denso(min(maximo,D)) {
        vector<Rango> razon;
        for (int a=0;a<=maximo;++a)
            for (int l=a;l<=L && (U(1)<<l)<=tres[a];++l) razon.push_back({a,l});
        assert(razon.size()<256);
        sort(razon.begin(),razon.end(),[](Rango x,Rango y){
            return (Amplio(tres[x.a])<<y.l)<(Amplio(tres[y.a])<<x.l);
        });
        for (auto [a,l]:razon) {
            orden[a][l]=ultimo;
            for (int j=I;j<=F;++j) {
                int e=0;
                while (tres[e]<(U(1)<<(j-l))) ++e;
                umbral[j][ultimo]=a+e;
            }
            ++ultimo;
        }
        for (int d=0;d<=denso;++d) tabla[d].resize(tres[d]);
        if (maximo>denso) extras.resize(tres[denso]);
        generar(0,0,0);
        for (int d=1;d<=denso;++d)
            for (U i=0;i<tabla[d].size();++i)
                tabla[d][i]=max(tabla[d][i],tabla[d-1][i%tres[d-1]]);
        for (U i=0;i<extras.size();++i) {
            auto &v=extras[i];
            sort(v.begin(),v.end(),[](const Fino &x,const Fino &y){return x.k>y.k;});
            size_t n=0;
            for (auto a:v) {
                if (a.k<=tabla[denso][i]) break;
                bool nuevo=true;
                for (size_t b=0;b<n;++b)
                    if (v[b].d<=a.d && a.c%tres[v[b].d]==v[b].c) {nuevo=false;break;}
                if (nuevo) v[n++]=a;
            }
            v.resize(n);
            guardados+=n;
        }
    }

    int consultar(int j,int d,U c) const {
        if (d<=denso) return umbral[j][tabla[d][c]];
        U i=c%tres[denso];
        for (const auto &a:extras[i]) if (a.d<=d && c%tres[a.d]==a.c) return umbral[j][a.k];
        return umbral[j][tabla[denso][i]];
    }
};

using Fila=array<U,31>;
struct Cuenta {
    const Precios &precio;
    int tope;
    array<Fila,F+1> filas{};
    Fila fin[17][2][2]{};
    void rama(int j,int impares,U c,int s,int minimo) {
        int d=min(tope,6+impares);
        int u=precio.consultar(j,d,c);
        int v=s ? precio.consultar(j,d+1,3*c+c%3)-1 : precio.consultar(j,d-1,c/3)+1;
        minimo=max(minimo,max(u,v)-impares);
        if (minimo>30) return;
        ++filas[j][minimo];
        if (j==F) {
            ++fin[impares][c%3-1][s][minimo];
            return;
        }
        // Si el sitio tiene resto dos, ambos bits físicos conservan el signo.
        // En resto uno el signo es el bit físico y el próximo signo es libre.
        for (int b:{0,1}) {
            bool fija=c%3==1;
            int impar=fija?s:b, hijo=fija?b:s;
            int e=min(tope,6+impares+impar);
            U y=impar?3*c+1:c;
            y=(y+(y%2)*tres[e])/2;
            if (y>=tres[e]) y-=tres[e];
            rama(j+1,impares+impar,y,hijo,minimo);
        }
    }
};

Fila datos[729][2];
int main(int argc,char **argv) {
    if (argc!=4 && argc!=5) return 1;
    for (int k=1;k<int(size(tres));++k) tres[k]=3*tres[k-1];
    const int tope=stoi(argv[2]);
    assert(6<=tope && tope<=22);
    ifstream f(argv[1]);
    ofstream out(argv[3]);
    out.exceptions(ios::failbit|ios::badbit);
    string linea;
    getline(f,linea);
    assert(linea=="w,c,s,masa");
    U total=0;
    while (getline(f,linea)) {
        replace(linea.begin(),linea.end(),',',' ');
        istringstream a(linea);
        int w,c,s;
        U n;
        a>>w>>c>>s>>n;
        assert(a && w>=19 && w<=30 && c>=0 && c<729 && c%3 && (s==0 || s==1));
        datos[c][s][w]=n;
        total+=n;
    }
    assert(total==261167652556696ULL);
    ofstream dist;
    if (argc==5) {
        dist.open(argv[4]);
        dist.exceptions(ios::badbit|ios::failbit);
        dist<<"c,s,w,delta,z,final,cantidad\n";
    }
    Precios precio(tope);
    array<U,F+1> pendientes{};
    out<<"c,s";
    for (int w=19;w<=30;++w) out<<",w"<<w;
    out<<"\n";
    for (int c=1;c<729;++c) if (c%3) for (int s:{0,1}) {
        Cuenta a{precio,tope};
        a.rama(30,0,c,s,19);
        if (argc==5)
            for (int delta=0;delta<=16;++delta) for (int z:{0,1}) for (int u:{0,1}) {
                U k=0;
                for (int w=19;w<=30;++w) {
                    k+=a.fin[delta][z][u][w];
                    if (k) dist<<c<<','<<s<<','<<w<<','<<delta<<','<<z<<','<<u<<','<<k<<'\n';
                }
            }
        out<<c<<','<<s;
        for (int j=I;j<=F;++j) {
            U acum=0;
            for (int w=19;w<=30;++w) {
                acum+=a.filas[j][w];
                assert(acum<=(U(1)<<(j-30)));
                pendientes[j]+=acum*datos[c][s][w];
                if (j==F) out<<','<<acum;
            }
        }
        out<<"\n";
    }
    cerr<<"D "<<tope<<" reglas dispersas "<<precio.guardados<<"\n";
    for (int j=I;j<=F;++j)
        cout<<tope<<','<<j<<','<<pendientes[j]<<'\n';
}
