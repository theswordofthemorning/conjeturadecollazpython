// Zorro, misma progresión en las consultas de 16 y 30. El último signo
// se cuenta por separado. Hacia atrás se deshace un bloque impar-par^k.
// Las columnas C, B y A del laboratorio no se suman entre sí.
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
using Grande = unsigned __int128;
constexpr N M = 589824, U = N(9)<<30;
constexpr int H = 30, bits = H-16, B = 1<<bits, P = 2187;
constexpr int D[] = {2, 4, 5, 7};
using Datos = array<int,3>;
using Fila = array<N,10>;
using Filas = array<array<array<N,2>,729>,31>;
N pot[40]{1};
int topes[8]={0};
int precision;
int inversa(int a, int modulo) {
    int v=1;
    for (int i=0;i<a;++i) v=(v+(v%2)*modulo)/2;
    return v;
}

struct Formas {
    // Al agotar los factores de tres se obtuvo z+2^(H+h)u. El visitante
    // tras leer a pasos con d impares es (2^a (z+2^(H+h)u) - b)/3^d.
    // Se enumeran solamente los primeros cruces de pendiente.
    vector<int> origen[8][8];
    int inv[8][8]{};
    void mas(int h,int a,int d,int b) {
        if (h+a<=topes[d]) {
            assert(d==2 || d==4 || d==5 || d==7);
            const int m=pot[d];
            origen[h][d].push_back(b*inversa(a,m)%m);
            return;
        }
        if (d==precision) return;
        for (int l=1;h+a+l+precision-d-1<=topes[precision];++l)
            mas(h,a+l,d+1,(b<<l)+int(pot[d]));
    }
    Formas() {
        for (int d=0;d<=precision;++d) {
            while ((N(2)<<topes[d])<pot[d+2]) ++topes[d];
        }
        for (int h=4;h<=topes[precision]-precision;++h) {
            mas(h,0,0,0);
            for (int d:D) if (d<=precision) {
                int m=pot[d];
                inv[h][d]=inversa(16+h,m);
                for (int &r:origen[h][d]) r=r*inv[h][d]%m;
            }
        }
    }
};

struct Bolsas {
    // 0: fuera de Tres sitios. 1: tampoco llega a izquierda.
    // 2: tampoco llega a derecha. Se indexan por t módulo 3^d.
    Datos tabla[8][P];
    void iniciar(istream &f,int q) {
        Datos z{};
        for (int d=0;d<=precision;++d) fill_n(tabla[d],pot[d],z);
        for (int x=0;x<int(pot[q]);++x) {
            int a,b,c;
            f>>a>>b>>c;
            assert(f && a>=0 && b>=0 && c>=0);
            auto &l=tabla[precision][x%pot[precision]];
            l[0]+=a+b+c;
            l[1]+=a+c;
            l[2]+=a+b;
        }
        for (int d=precision;d>0;--d) for (int t=0;t<int(pot[d]);++t)
            for (int i=0;i<3;++i) tabla[d-1][t%pot[d-1]][i]+=tabla[d][t][i];
    }
};

struct Consulta {
    const Formas &formas;
    const Bolsas &peso;
    int t,limite;
    N n;
    vector<int> corte[3][8];
    bool entero[3]{};
    unsigned vez=0;
    unsigned visto[8][P]{};
    Consulta(const Formas &formas,const Bolsas &peso):formas(formas),peso(peso) {
        limite=H+topes[precision]-precision;
    }
    void nueva(int a, int v) {
        t=v;
        n=a+M*v;
        for (int i=0;i<3;++i) {
            entero[i]=false;
            for (int d:D) if (d<=precision) corte[i][d].clear();
        }
    }
    void frontera(int i,N z,int h) {
        assert(h>=4 && h<8);
        for (int d:D) if (d<=precision && !formas.origen[h][d].empty()) {
            // Basta el peor precio y el primer representante.
            assert((Grande(z)<<(topes[d]-h)) < Grande(n)*pot[d]);
            int m=pot[d];
            int base=(t+int(m)-int(z%m)*formas.inv[h][d]%m)%m;
            for (int y:formas.origen[h][d]) {
                int v=base+y;
                corte[i][d].push_back(v<m?v:v-m);
            }
        }
    }
    void sitio(int i,N y,int k,int e) {
        // Pendiente 2^k 3^e del visitante. Antes de cruzar no se
        // presuponen ni su peso final ni su reloj final.
        N a=pot[e]<<k;
        assert(0<y && y<a && (a>>k)==pot[e]);
        if (a<=U) {
            if (y<n) {
                entero[i]=true;
                return;
            }
            assert(a==U);
        }
        if (!e) {
            frontera(i,y,k-H);
            return;
        }
        if (y%3==0) return;
        int fin=limite-k-e+1;
        for (int l=(y%3==2?1:2);l<=fin;l+=2) {
            sitio(i,((y<<l)-1)/3,k+l,e-1);
            if (entero[i]) return;
        }
    }
    // Devuelve la suma de pesos aún libres tras el centro (d=2),
    // tras el centro o lado con dos cifras y tras cada cifra adicional.
    int quitar(int i,int d,int s) {
        int baja=0;
        for (int v:corte[i][d]) {
            if (visto[d][v]==vez) continue;
            visto[d][v]=vez;
            if (d>2 && visto[2][v%9]==vez) continue;
            if (d>4 && visto[4][v%81]==vez) continue;
            if (d>5 && visto[5][v%243]==vez) continue;
            baja+=peso.tabla[d][v][s];
        }
        return baja;
    }
    int cruzar(int s16,int s30,Fila &fila) {
        int b=s16+1,c=s30+1;
        ++vez;
        int l=peso.tabla[0][0][b]-quitar(0,2,b);
        assert(l>=0);
        fila[4]+=l;
        if (entero[c]) return 0;
        fila[5]+=l;
        for (int j=0;j<4 && D[j]<=precision;++j) {
            int d=D[j];
            if (j) l-=quitar(0,d,b);
            l-=quitar(c,d,b);
            assert(l>=0);
            fila[6+j]+=l;
        }
        return l;
    }
    void origen(int r,N x,int w0,int u,Fila& fila,Filas& grupos) {
        int s=-1,w=w0;
        N y=x+pot[w0+2]*u;
        for (int j=16;j<H;++j) {
            if (s<0 && y%3==1) s=y%2;
            w+=y%2;
            y=(y%2 ? 3*y+1 : y)/2;
            if (pot[w]<(N(2)<<j)) return;
        }
        assert(19<=w && y%3 && y<pot[w+2]);
        ++fila[0];
        nueva(r,u);
        sitio(0,y,0,w+2);
        if (entero[0]) return;
        ++fila[1];
        assert(w<=30);
        fila[2]+=2*peso.tabla[0][0][0];
        ++vez;
        fila[3]+=2*(peso.tabla[0][0][0]-quitar(0,2,0));
        sitio(1,y/3,0,w+1);
        sitio(2,3*y+y%3,0,w+3);
        for (int b:{0,1}) grupos[w][y%729][b]+=cruzar(s<0?b:s,b,fila);
    }
};

struct Padre {
    int r,l;
    Bolsas bolsa;
};

int main(int argc,char** argv) {
    if (argc!=8) return 1;
    ifstream entrada(argv[1]);
    ofstream out(argv[2]), hist(argv[3]);
    hist.exceptions(ios::failbit|ios::badbit);
    out.exceptions(ios::failbit|ios::badbit);
    int q=stoi(argv[4]);
    precision=stoi(argv[5]);
    int n=stoi(argv[6]), hilos=stoi(argv[7]);
    assert(q>=precision && q<=7 && n>=1 && n<=6800 && hilos>=1);
    assert(precision==2 || precision==4 || precision==5 || precision==7);
    for (int i=1;i<40;++i) pot[i]=3*pot[i-1];
    Formas formas;
    out<<"r,altas,sin_f2,doble_tres,doble_c4,signo16,lado30,con2,con4,con5,con7\n";
    hist<<"w,c,s,masa\n";
    Filas total{};
    constexpr int paso=16;
    vector<Padre> datos(paso);
    vector<Filas> perfiles(paso);
    for (int j=0;j<n;j+=paso) {
        int fin=min(n-j,paso);
        for (int i=0;i<fin;++i) {
            auto &a=datos[i];
            entrada>>a.r>>a.l;
            assert(entrada && 0<a.r && a.r<int(M));
            a.bolsa.iniciar(entrada,q);
        }
        array<Fila,paso> cuenta{};
        #pragma omp parallel for schedule(dynamic) num_threads(hilos)
        for (int i=0;i<fin;++i) {
            auto &a=datos[i];
            auto &f=cuenta[i];
            N x=a.r;
            int w=0;
            for (int k=0;k<16;++k) {
                w+=x%2;
                x=(x%2 ? 3*x+1 : x)/2;
            }
            assert(11<=w && w<=16 && x%3);
            Consulta prueba(formas,a.bolsa);
            perfiles[i]=Filas{};
            for (int u=0;u<B;++u) prueba.origen(a.r,x,w,u,f,perfiles[i]);
            assert(f[1]==N(a.l));
            for (int k=3;k<10;++k) assert(f[k]<=f[k-1]);
        }
        for (int i=0;i<fin;++i) {
            out<<datos[i].r;
            for (N v:cuenta[i]) out<<','<<v;
            out<<'\n';
            for (int w=19;w<=30;++w) for (int c=1;c<729;++c)
                for (int s:{0,1}) total[w][c][s]+=perfiles[i][w][c][s];
        }
        if ((j+fin)%160==0) cerr<<j+fin<<endl;
    }
    for (int w=19;w<=30;++w) for (int c=1;c<729;++c) if (c%3)
        for (int s:{0,1}) hist<<w<<','<<c<<','<<s<<','<<total[w][c][s]<<'\n';
    out.close();
    hist.close();
}
