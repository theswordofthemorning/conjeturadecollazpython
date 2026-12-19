// Inversión individual paso a paso, sin enumerar plantillas. A cada
// rama física se le aplican directamente sus extensiones ternarias.
// Los signos de la fecha 16 se reconstruyen desde la 30.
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
constexpr U inicial=589824, paso=inicial<<14;
constexpr int P=2187;
U pot[38]{1};
using Fila=array<U,10>;
using Hist=array<array<array<U,2>,729>,31>;

struct Visitas {
    // Tiempo del visitante j, factores de tres sin consumir e
    // (negativo tras agotar los iniciales). La pendiente de la
    // comparación es paso*3^max(0,-e).
    int b=0;
    bool todas=false, alguna=false;
    array<uint8_t,P> perdida;

    void explorar(U n,U y,int e,int j,int resto) {
        int q=max(0,-e);
        U l=pot[max(e,0)]<<j;
        assert(l>y && (l>>j)==pot[max(e,0)] && y>0);
        if (l<=paso*pot[q]) {
            if (y<n) {
                if (!q) todas=true;
                else {
                    assert(q==2 || q==4 || q==5 || q==7);
                    int r=(b+(resto<<14))%pot[q];
                    if (!alguna) perdida.fill(99);
                    alguna=true;
                    for (;r<P;r+=pot[q]) perdida[r]=min(int(perdida[r]),q);
                }
                return;
            }
            assert(l==paso*pot[q]);
        }
        if (e==-7) return;
        if (e>0) {
            if (y%3==0) return;
            if (y%3==2) explorar(n,(2*y-1)/3,e-1,j+1,resto);
        } else {
            int r=0;
            while (((y+l*r)*2)%3!=1) ++r;
            assert(r<3);
            explorar(n+paso*pot[q]*r,(2*(y+r*l)-1)/3,e-1,j+1,resto+r*pot[q]);
        }
        if (!todas && j+e<37) explorar(n,2*y,e,j+1,resto);
    }
    void iniciar(int t,U n,U y,int e) {
        b=t;
        todas=alguna=false;
        explorar(n,y,e,0,0);
    }
};

struct Perfil {
    int r,base,total[3]{};
    array<array<int,3>,P> libres;
    Fila cuenta{};
    Visitas centros,iz,de;

    void abrir(istream &entrada) {
        entrada>>r>>base;
        assert(0<r && r<int(inicial));
        for (auto &v:libres) {
            int l,a,b;
            entrada>>l>>a>>b;
            assert(entrada);
            v={l+a+b,l+b,l+a};
            for (int s:{0,1,2}) total[s]+=v[s];
        }
    }
    void sumar(int s16,int s30,int w,int c,Hist &hist) {
        auto &sitio=s30?de:iz;
        int b=1+s16;
        int todos=total[0], f=total[b];
        int cuenta4=todos, signado=f, bajo=f;
        array<int,4> asig{};
        if (sitio.todas) bajo=0;
        if (centros.alguna || (sitio.alguna && !sitio.todas)) {
            for (int t=0;t<P;++t) {
                const auto &l=libres[t];
                int u=centros.alguna?centros.perdida[t]:99;
                if (u==2) {
                    cuenta4-=l[0];
                    signado-=l[b];
                    if (!sitio.todas) bajo-=l[b];
                }
                if (!sitio.todas) {
                    int v=sitio.alguna?min(u,int(sitio.perdida[t])):u;
                    if (v<=7) asig[v==2?0:v==4?1:v==5?2:3]+=l[b];
                }
            }
        }
        cuenta[2]+=todos;
        cuenta[3]+=cuenta4;
        cuenta[4]+=signado;
        cuenta[5]+=bajo;
        if (sitio.todas) return;
        for (int j=0;j<4;++j) {
            f-=asig[j];
            assert(f>=0);
            cuenta[6+j]+=f;
        }
        hist[w][c][s30]+=f;
    }
    void partir(int j,int t,U y,int w,int espera,Hist &hist) {
        if (pot[w]<(U(1)<<j)) return;
        if (j==30) {
            ++cuenta[0];
            U n=r+inicial*t;
            centros.iniciar(t,n,y,w+2);
            if (centros.todas) return;
            ++cuenta[1];
            iz.iniciar(t,n,y/3,w+1);
            de.iniciar(t,n,3*y+y%3,w+3);
            for (int s:{0,1}) {
                int b=s;
                for (int k=13;k>=0;--k)
                    if (espera>>(k*2)&2) b=(espera>>(k*2))&1;
                sumar(b,s,w,int(y%729),hist);
            }
            return;
        }
        for (int f:{0,1}) {
            U z=y+pot[w+2]*f;
            int b=espera;
            if (z%3==1) b|=(2+int(z%2))<<(2*(j-16));
            partir(j+1,t+(f<<(j-16)),z%2?(3*z+1)/2:z/2,w+z%2,b,hist);
        }
    }
    void calcular(Hist &hist) {
        U y=r;
        int w=0;
        for (int i=0;i<16;++i) {
            w+=y%2;
            y=y%2?(3*y+1)/2:y/2;
        }
        partir(16,0,y,w,0,hist);
        assert(cuenta[1]==U(base));
    }
};

int main(int argc,char** argv) {
    if (argc!=6) return 2;
    ifstream m16(argv[1]), m30(argv[2]), agregados(argv[3]);
    string linea;
    getline(m30,linea);
    getline(agregados,linea);
    int n=stoi(argv[4]), hilos=stoi(argv[5]);
    assert(n>0 && n<=6800 && hilos>0);
    for (int j=1;j<38;++j) pot[j]=3*pot[j-1];
    constexpr int bloque=16;
    vector<Hist> hist(bloque);
    for (int i=0;i<n;i+=bloque) {
        int k=min(bloque,n-i);
        vector<Perfil> datos(k);
        for (auto &x:datos) x.abrir(m16);
        #pragma omp parallel for schedule(dynamic) num_threads(hilos)
        for (int j=0;j<k;++j) datos[j].calcular(hist[j]);
        for (auto &x:datos) {
            getline(m30,linea);
            replace(linea.begin(),linea.end(),',',' ');
            istringstream f(linea);
            U r;
            f>>r;
            assert(r==U(x.r));
            for (auto v:x.cuenta) {
                f>>r;
                if (r!=v) cerr<<linea<<" obtenido "<<v<<" esperado "<<r<<endl;
                assert(f && r==v);
            }
        }
        if ((i+k)%160==0) cerr<<i+k<<endl;
    }
    if (n<6800) return 0;
    assert(!getline(m30,linea));
    int k=0;
    while (getline(agregados,linea)) {
        replace(linea.begin(),linea.end(),',',' ');
        istringstream f(linea);
        int w,c,s;
        U v,total=0;
        f>>w>>c>>s>>v;
        for (auto &a:hist) {
            total+=a[w][c][s];
            a[w][c][s]=0;
        }
        assert(f && total==v);
        ++k;
    }
    assert(k==12*486*2);
    for (auto &a:hist) assert(a==Hist{});
    cout<<"Coinciden los diez recuentos de cada padre y los "<<k<<" coeficientes del corte 30.\n";
}
