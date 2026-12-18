// Tres sitios a fecha 30. El dígito que agota la pendiente sirve para los tres.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using N = uint64_t;
using A = __uint128_t;
using Fila = vector<uint16_t>;
constexpr N padre=212383, salto=589824;
constexpr int tope=14, deuda=15;
constexpr int largo=1<<14;
array<N,41> tres{1};

enum Cara {Centro,Izquierda,Derecha};
unsigned leer(unsigned ficha,Cara cara) {
    return (ficha>>(4*cara))&15;
}
unsigned estado(unsigned ficha,unsigned q) {
    if (leer(ficha,Centro)<=q) return 0;
    bool i=leer(ficha,Izquierda)<=q, d=leer(ficha,Derecha)<=q;
    if (i && d) return 1;
    return i ? 2 : d ? 3 : 4;
}
struct Trabajo {
    Fila tabla;
    int presupuesto, final, escala;
    N modulo, paso;
    N llamados=0, aciertos=0;
    Trabajo(int j,int q):tabla(tres[q],0xfff), presupuesto(q), final(j),escala(j-16),
                          modulo(tres[q]),paso(N(9)<<j) {
        assert(j>=16 && j<=30 && 0<=q && q<=tope);
        while ((N(1)<<(final+1-j))<tres[q+2]) ++final;
    }
    void marcar(N t,int q,Cara tipo) {
        int valor=4*tipo;
        unsigned bits=unsigned(q)<<valor;
        unsigned tapar=~(15u<<valor);
        N salto3=tres[q];
        for (N i=t%salto3;i<modulo;i+=salto3) {
            unsigned e=tabla[i];
            if (leer(e,tipo)>unsigned(q))
                tabla[i]=uint16_t((e&tapar)|bits);
        }
    }
    void visitar(A x,N t,int k,int e,Cara tipo) {
        ++llamados;
        if (k+e+presupuesto>final) return;
        int q=max(0,-e);
        assert(q<=presupuesto && t<(tres[q]<<escala) && k<=final && x>0);
        A p=A(tres[max(0,e)])<<k;
        A m=A(paso)*tres[q];
        N n=padre+salto*t;
        if (p<=m) {
            if (x<n) {
                ++aciertos;
                marcar(t,q,tipo);
                return;
            }
            // Si falla, es necesario tratar el borde de la progresión por separado.
            assert(p==m);
        }
        if (e==-presupuesto) return;
        if (e>0) {
            if (x%3==0) return;
            if (x%3==2) visitar((2*x-1)/3,t,k+1,e-1,tipo);
        } else {
            unsigned b=0;
            while ((x+b*p)%3!=2) ++b;
            assert(b<3);
            visitar((2*(x+b*p)-1)/3,t+(b*tres[q]<<escala),k+1,e-1,tipo);
        }
        if (k+e+presupuesto<final) visitar(2*x,t,k+1,e,tipo);
    }
    int calcular(N a) {
        fill(tabla.begin(),tabla.end(),0xfff);
        N y=574085+1594323*a;
        int w=11;
        for (int i=0;i<escala;++i) {
            w+=int(y&1);
            y=(y&1 ? 3*y+1 : y)/2;
        }
        assert(y%3);
        visitar(y,a,0,w+2,Centro);
        visitar(y/3,a,0,w+1,Izquierda);
        visitar(3*y+y%3,a,0,w+3,Derecha);
        return w;
    }
};
using Totales=array<N,5>;
void escribir(ostream &f,const Totales &v) {
    for (auto x:v) f<<','<<x;
}

int main(int argc,char** argv) {
    if (argc!=6) {
        cerr<<"Uso cruce30 PERFIL Q DESDE HASTA DETALLE\n";
        return 2;
    }
    for (size_t i=1;i<tres.size();++i) tres[i]=3*tres[i-1];
    string perfil;
    ifstream fuente(argv[1]);
    fuente>>perfil;
    int q=stoi(argv[2]), desde=stoi(argv[3]),hasta=stoi(argv[4]);
    assert(perfil.size()==largo && 0<=desde && desde<hasta && hasta<=largo && q>=0 && q<=tope);
    Trabajo origen(16,q), fin(30,q);
    origen.calcular(0);
    vector<unsigned char> base(tres[q]);
    Totales t16{};
    for (N t=0;t<tres[q];++t) {
        auto s=estado(origen.tabla[t],unsigned(q));
        ++t16[s];
        base[t]=s<2;
    }
    if (q==14) assert(t16[0]+t16[1]==991372);
    cout<<"Corte 16";
    escribir(cout,t16);
    cout<<'\n';
    ofstream tabla(argv[5]);
    tabla<<"a,perfil,w,q,centro,ambos,izquierda,derecha,libre,c_nuevo,b_nuevo,i_nueva,d_nueva,libre_nuevo\n";
    array<Totales,15> totales{}, sin16{};
    int filas=0;
    for (int a=desde;a<hasta;++a) {
        if (perfil[a]=='.' || perfil[a]=='=') continue;
        int w=fin.calcular(N(a));
        array<array<N,2>,4096> datos{};
        for (N t=0;t<tres[q];++t) ++datos[fin.tabla[t]][base[t]];
        array<Totales,15> porfila{}, filtrado{};
        for (unsigned k=0;k<4096;++k) {
            auto v=datos[k][0]+datos[k][1];
            if (!v) continue;
            assert(perfil[a]=='-' || perfil[a]=='<' || perfil[a]=='>');
            assert(estado(k,0)==(perfil[a]=='-' ? 4u : perfil[a]=='<' ? 2u : 3u));
            assert(!datos[k][1] || estado(k,unsigned(q))<2);
            for (int d=0;d<=q;++d) {
                auto s=estado(k,unsigned(d));
                porfila[d][s]+=v;
                totales[d][s]+=v;
                filtrado[d][s]+=datos[k][0];
                sin16[d][s]+=datos[k][0];
            }
        }
        for (int d=0;d<=q;++d) {
            tabla<<a<<','<<perfil[a]<<','<<w<<','<<d;
            escribir(tabla,porfila[d]);
            escribir(tabla,filtrado[d]);
            tabla<<'\n';
        }
        if ((++filas)%200==0) cerr<<filas<<" filas\n";
    }
    cout<<"Filas "<<filas<<" nodos "<<fin.llamados<<" visitas "<<fin.aciertos<<'\n';
    cout<<"q,centro,ambos,izquierda,derecha,libre,c_nuevo,b_nuevo,i_nueva,d_nueva,libre_nuevo\n";
    for (int d=0;d<=q;++d) {
        cout<<d;
        escribir(cout,totales[d]);
        escribir(cout,sin16[d]);
        cout<<'\n';
    }
}
