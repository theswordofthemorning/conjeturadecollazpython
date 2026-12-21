// Segundo recorrido del recuento de Codex B para J=389, W>=248.
// Enumerar los prefijos a través del cociente de x+1 por 65536.
// Los contadores por coste son enteros de 384 bits, sin compresión.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace energia {
using namespace std;
using U=uint64_t;
using A=__uint128_t;
constexpr int J=389, W=248, UMBRAL=20480, T=42, N=400;
constexpr int B=16384;
constexpr int LIM=6;

struct Cuenta {
    U c[LIM];
    bool menor(const Cuenta &v) const {
        for (int k=LIM-1;k>=0;--k) if (c[k]!=v.c[k]) return c[k]<v.c[k];
        return false;
    }
    void agregar(const Cuenta &v) {
        A acarreo=0;
        for (int h=0;h<LIM;++h) {
            acarreo+=A(c[h])+v.c[h];
            c[h]=U(acarreo);
            acarreo>>=64;
        }
        assert(!acarreo);
    }
    void quitar(const Cuenta &v) {
        U deuda=0;
        for (int h=0;h<LIM;++h) {
            A pago=A(v.c[h])+deuda;
            deuda=(A(c[h])<pago);
            c[h]-=U(pago);
        }
        assert(!deuda);
    }
};
static_assert(sizeof(Cuenta)==48);

template<int M> string decimal(array<U,M> a) {
    string s;
    bool hay;
    do {
        A r=0;
        hay=false;
        for (int i=M-1;i>=0;--i) {
            r=(r<<64)+a[i];
            a[i]=U(r/10);
            hay|=bool(a[i]);
            r%=10;
        }
        s+=char('0'+r);
    } while (hay);
    reverse(s.begin(),s.end());
    return s;
}
ostream &operator<<(ostream &s,const Cuenta &a) {
    array<U,LIM> b;
    copy_n(a.c,LIM,b.begin());
    return s<<decimal<LIM>(b);
}

struct Precio { int abajo,arriba; };
Precio coste[N][N];
int piso[N];
A tres[T+1];

void iniciar(const string &archivo) {
    ifstream f(archivo);
    assert(f);
    for (int j=16;j<=J;j++) {
        int t,m;f>>t>>piso[j]>>m;
        assert(t==j&&m==j+10&&piso[j]==1+4961*j/7863);
        for (int w=j==16?10:piso[j];w<=m;w++) {
            int u;auto &c=coste[j][w];
            f>>u>>c.abajo>>c.arriba;
            assert(u==w&&c.arriba==c.abajo+1&&c.abajo>=0);
        }
    }
    int sobra;
    assert(!(f>>sobra)&&f.eof());
    tres[0]=1;
    for (int w=1;w<=T;w++) tres[w]=3*tres[w-1];
}
using Fila=vector<Cuenta>;
using Capa=array<array<Fila,4>,N>;
const Cuenta uno{{1,0,0,0,0,0}};

void exportar(const Capa &c,int primero,int ultimo,bool banderas,const string &archivo) {
    ofstream f(archivo,ios::binary);
    assert(f);
    for (int z=0;z<4;z+=(banderas?1:2)) for (int w=primero;w<=ultimo;w++) {
        auto &p=c[w][z];
        assert(p.size()==B+2);
        f.write(reinterpret_cast<const char*>(p.data()),p.size()*sizeof(Cuenta));
    }
    f.close();
    assert(f);
}

// Recalcula la distribución con las dos capas por separado. La última
// posición contiene el total sin cota de energía, no un intervalo más.
void sufijos(Capa &actual,bool signo,bool alto,const string &ruta) {
    const int minimo=signo?16:T;
    const int modos=signo?4:1;
    const int b=signo?B:UMBRAL;
    Capa otra;
    for (int w=piso[J];w<=J+10;w++) for (int c=0;c<modos;c++) {
        auto &v=actual[w][c];
        v.assign(b+2,w>=W?uno:Cuenta{});
    }
    for (int j=J-1;j>=minimo;j--) {
        int ini=j==16?10:piso[j];
        for (int w=ini;w<=j+10;w++) {
            const auto &t=coste[j][w];
            const int e=signo?t.abajo/32:alto?t.arriba:t.abajo;
            for (int c=0;c<modos;c++) {
                bool dos=c<2, veto=signo&&(c%2||w==piso[j]);
                bool par=w>=piso[j+1]&&(dos||!veto);
                int imp=dos&&veto;
                int otro=signo&&dos?2+int(veto):0;
                const Fila &i=actual[w+1][imp];
                assert(int(i.size())==b+2);
                Fila &v=otra[w][c];
                v.resize(b+2);
                if (!par) {
                    copy(i.begin(),i.end(),v.begin());
                    continue;
                }
                const Fila &p=actual[w][otro];
                assert(int(p.size())==b+2);
                int h=min(e,b+1);
                copy_n(i.begin(),h,v.begin());
                for (int k=h;k<=b;k++) {
                    v[k]=i[k]; v[k].agregar(p[k-h]);
                }
                v[b+1]=i[b+1];v[b+1].agregar(p[b+1]);
            }
        }
        // Intercambio de filas, incluyendo los pesos que dejan de ser válidos.
        for (int w=ini;w<=j+10;w++)
            for (int c=0;c<modos;c++) actual[w][c].swap(otra[w][c]);
        for (int c=0;c<modos;c++) {
            Fila{}.swap(otra[j+11][c]);
            Fila{}.swap(actual[j+11][c]);
        }
        if (signo && j==32) exportar(actual,piso[j],42,true,ruta+"/desde32.bin");
        if (signo && j==16) exportar(actual,10,26,false,ruta+"/desde16.bin");
    }
}

struct Estado {
    A v;       // Sitio más uno.
    A numerador;
    int w;
    Estado elevar(int j,int siguiente) const {
        A u=v+(siguiente?tres[w]:0);
        if (u%2==0) return {3*(u/2),numerador*3,w+1};
        return {(u+1)/2,numerador+(A(1)<<j),w};
    }
    bool pasa(int j) const {
        return w>=piso[j] && numerador*8<=5*tres[w];
    }
    int redondeo(bool arriba) const {
        return int(((numerador<<15)+(arriba?tres[w]-1:0))/tres[w]);
    }
};
struct Parejas {
    Estado origen, y[6];
    int cantidad;
};
U cantidades[T+1][T+1], energias[T+1][T+1];
Cuenta bruta{},neta{},rival{};
U positivos=0;
Capa inferior, superior;
array<Fila,N> perfil;

bool prefijo(int j,const Parejas &p) {
    const auto &x=p.origen;
    bool queda=false;
    if (j==T) {
        Cuenta a=inferior[x.w][0][UMBRAL-x.redondeo(true)];
        Cuenta b{};
        for (int i=0;i<p.cantidad;i++) {
            auto &y=p.y[i];
            b.agregar(superior[y.w][0][UMBRAL-y.redondeo(false)]);
        }
        bruta.agregar(a);rival.agregar(b);
        if (b.menor(a)) {
            a.quitar(b);neta.agregar(a);
            positivos++;
            queda=true;
        }
    } else {
        for (int bit=0;bit<2;bit++) {
            Parejas q;
            q.cantidad=0;
            q.origen=x.elevar(j,bit);
            if (!q.origen.pasa(j+1)) continue;
            bool sirve=true;
            for (int i=0;i<p.cantidad;i++) {
                Estado z=p.y[i].elevar(j,bit);
                if (!z.pasa(j+1)) continue;
                if (z.w>=q.origen.w) {
                    int e=z.w-q.origen.w;
                    A v=q.origen.v*tres[e];
                    if (v>=z.v && v-z.v<(A(1)<<e)) {sirve=false;break;}
                }
                int h=0;
                while (h<q.cantidad && (q.y[h].w!=z.w || q.y[h].v!=z.v)) h++;
                if (h==q.cantidad) q.y[q.cantidad++]=z;
            }
            if (sirve && prefijo(j+1,q)) queda=true;
        }
    }
    if (queda) {
        int e=x.redondeo(false);
        ++cantidades[j][x.w];energias[j][x.w]+=e;
        if (j==T) ++perfil[x.w][e].c[0];
    }
    return queda;
}

struct Momento {
    array<A,LIM+1> c{};
    void mas(const Cuenta &u,U escala) {
        for (int i=0;i<LIM;i++) c[i]+=A(u.c[i])*escala;
    }
    string valor() {
        array<U,LIM+1> z{};
        for (int i=0;i<LIM;i++) {
            z[i]=U(c[i]);c[i+1]+=c[i]>>64;
        }
        z[LIM]=U(c[LIM]); assert(A(z[LIM])==c[LIM]);
        return decimal<LIM+1>(z);
    }
};

void momentos(const string &ruta) {
    ofstream f(ruta+"/prefijos.txt");
    for (int j=16;j<=T;j++) for (int w=piso[j];w<=j;w++)
        if (cantidades[j][w])
            f<<j<<' '<<w<<' '<<cantidades[j][w]<<' '<<energias[j][w]<<'\n';
    // Se extiende con el coste redondeado por defecto. Dentro de
    // cada paso se leen únicamente las filas del instante anterior.
    array<Fila,N> nuevo;
    for (int j=T;j<J;j++) {
        for (int w=piso[j+1];w<=j+1;w++) {
            auto &destino=nuevo[w];
            if (w-1>=piso[j]) destino=perfil[w-1];
            else destino.assign(UMBRAL+1,Cuenta{});
            if (w<=j) {
                int e=coste[j][w].abajo;
                for (int b=e;b<=UMBRAL;b++) destino[b].agregar(perfil[w][b-e]);
            }
            Momento cuenta,suma;
            for (int b=0;b<=UMBRAL;b++) {
                cuenta.mas(destino[b],1);
                suma.mas(destino[b],b);
            }
            string n=cuenta.valor();
            if (n!="0") f<<j+1<<' '<<w<<' '<<n<<' '<<suma.valor()<<'\n';
        }
        for (int w=piso[j+1];w<=j+1;w++) perfil[w].swap(nuevo[w]);
        if (piso[j+1]>piso[j]) {
            Fila{}.swap(perfil[piso[j]]); Fila{}.swap(nuevo[piso[j]]);
        }
    }
    f.close(); assert(f);
}

void base(const string &ruta) {
    sufijos(inferior,false,true,ruta);
    sufijos(superior,false,false,ruta);
    for (int w=piso[T];w<=T;w++) perfil[w].resize(UMBRAL+1);
    Parejas p;
    p.origen={tres[16],0,16};
    p.cantidad=6;
    for (int i=0;i<6;i++) p.y[i]={tres[15-i],0,15-i};
    bool hay=prefijo(16,p);
    assert(hay);
    ofstream f(ruta+"/base.txt");
    f<<"prefijos "<<positivos<<"\nbruta "<<bruta<<"\nriesgo "<<rival
        <<"\nneta "<<neta<<"\nescala 32768 "<<UMBRAL<<'\n';
    f.close(); assert(f);
    momentos(ruta);
}
} // namespace energia

#ifndef ENERGIA_SIN_MAIN
int main(int argc,char **argv) {
    using namespace energia;
    if (argc!=4) throw invalid_argument("base|avisos precios directorio");
    U uno64=1;
    assert(*reinterpret_cast<unsigned char*>(&uno64)==1);
    iniciar(argv[2]);
    const string modo=argv[1],ruta=argv[3];
    if (modo=="base") base(ruta);
    else if (modo=="avisos") sufijos(superior,true,false,ruta);
    else throw invalid_argument("Falta elegir base o avisos");
    cout<<"Energía "<<modo<<" completa\n";
}
#endif
