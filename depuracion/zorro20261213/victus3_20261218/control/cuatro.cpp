// Dos y cuatro impares adicionales, centro de T, para cada plazo h de 16 a H.
// No se corta el reloj del visitante. El corte de pares se comprueba al usarlo.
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

using U = uint64_t;
using D = unsigned __int128;
constexpr U M = 589824;
constexpr int HMAX = 30;
constexpr int TODOS = (1 << 9) - 1;
U tres[HMAX+5];

struct Prueba {
    int a, t, h, w;
    U n, paso;
    int cuatro = 0;
    int raices = 0;
    int dos = 0;
    U x;
    // Al llegar aquí restan r de las w+2 entradas impares. B es la pendiente
    // del sitio y respecto del parámetro v de n+paso*v. Pares aún posibles e.
    void invertir(U y, U B, int r, int e) {
        if (y<n && B<=paso) {
            dos=1;
            cuatro=TODOS;
            return;
        }
        // Si un cruce dependiese de v se rechazaría el recuento.
        assert(y>=n && B>=paso);
        if (!r) {
            // En este nivel, con un par menos se habría conseguido ya un menor.
            assert(e==0 && B==(U(1)<<(h+4)));
            // Quedan dos impares. Una duplicación en cualquier posición no
            // permite alcanzar un menor. La primera impar tampoco basta.
            assert(D(2)*y-1>=3*n && 2*B>3*paso);
            assert(D(8)*y>9*(n+1) && 8*B>9*paso);
            int v=0;
            while ((y+1+B*v)%9) ++v;
            assert(v<9);
            U m=4*((y+1+B*v)/9)-1;
            assert(0<m && m<n+paso*v && 4*B<9*paso);
            int b=(t+(1<<(h-16))*v)%9;
            cuatro |= 1<<b;
            ++raices;
            return;
        }
        if (y%3==2) invertir((2*y-1)/3,2*(B/3),r-1,e);
        if (dos || !e) {
            if (!dos) {
                // El siguiente par deja como máximo r+2 impares. Aplicar
                // 2^k (y'+1) <= 3^k n para una fuente estrictamente menor.
                assert((D(2*y+1)<<(r+2))>D(tres[r+2])*n);
                assert((D(2*B)<<(r+2))>=D(tres[r+2])*paso);
            }
            return;
        }
        invertir(2*y,2*B,r,e-1);
    }

    Prueba(int a, int t, int h, int w, U x) : a(a),t(t),h(h),w(w),
        n(a+M*t),paso(U(9)<<h),x(x) {
        invertir(x,tres[w+2],w+2,h-w+2);
    }
};

struct Cuenta {
    U sin_dos=0, sin_cuatro=0, ramas_nuevas=0, celdas=0, dobles=0;
    int maximo=0;
};

struct Padre {
    int a, H;
    array<Cuenta,HMAX+1> tabla{};
    string eventos;
    void buscar(int h, int t, U x, int w, int antes, int base) {
        Prueba p(a,t,h,w,x);
        if (p.dos) return;
        Cuenta &c=tabla[h];
        ++c.sin_dos;
        int cuantos=__builtin_popcount(p.cuatro);
        c.sin_cuatro+=9-cuantos;
        c.dobles+=(cuantos>=2);
        c.maximo=max(c.maximo,cuantos);
        assert((antes & ~p.cuatro)==0);
        if (h==16) base=p.cuatro;
        if (h>16 && p.cuatro!=antes) {
            ++c.ramas_nuevas;
            c.celdas+=__builtin_popcount(p.cuatro & ~antes);
            ostringstream salida;
            salida<<a<<','<<h<<','<<t<<','<<w<<','<<x<<','<<base<<','<<antes<<','<<p.cuatro<<','<<p.raices<<'\n';
            eventos+=salida.str();
        }
        if (h==H || cuantos==9) return;
        for (int b=0;b<2;++b) {
            U y=x+b*tres[w+2];
            int paridad=y&1;
            buscar(h+1,t+(b<<(h-16)),paridad ? (3*y+1)/2 : y/2,w+paridad,p.cuatro,base);
        }
    }
    void explorar() {
        int w=0;
        U x=a;
        for (int i=0;i<16;++i) {
            w+=x&1;
            x=x%2 ? (3*x+1)/2 : x/2;
        }
        buscar(16,0,x,w,0,0);
        assert(tabla[16].sin_dos==1);
    }
};

int main(int argc, char **argv) {
    if (argc!=5) return 2;
    ifstream entrada(argv[1]);
    int H=stoi(argv[2]);
    if (!entrada || H<16 || H>HMAX) return 2;
    ofstream ramas(argv[3]), totales(argv[4]);
    if (!ramas || !totales) return 2;
    tres[0]=1;
    for (int i=1;i<=H+4;++i) tres[i]=3*tres[i-1];
    vector<Padre> padres;
    string linea;
    while (getline(entrada,linea)) {
        istringstream fila(linea);
        Padre p{};
        p.H=H;
        if (!(fila>>p.a) || p.a<1 || p.a>=int(M)) return 2;
        padres.push_back(p);
    }
    assert(padres.size()==6800);
    #pragma omp parallel for schedule(dynamic,8)
    for (int i=0;i<int(padres.size());++i) padres[i].explorar();
    ramas<<"a,h,t,w,x,base,antes,ahora,raices\n";
    totales<<"a,h,sin_dos,sin_cuatro,ramas_nuevas,celdas,dobles,maximo\n";
    for (auto &p:padres) {
        ramas<<p.eventos;
        for (int h=16;h<=H;++h) {
            auto &c=p.tabla[h];
            totales<<p.a<<','<<h<<','<<c.sin_dos<<','<<c.sin_cuatro<<','<<c.ramas_nuevas<<','
                 <<c.celdas<<','<<c.dobles<<','<<c.maximo<<'\n';
            assert(c.maximo<9);
        }
    }
    return ramas && totales ? 0 : 1;
}
