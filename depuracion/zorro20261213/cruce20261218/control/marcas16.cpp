// Máscaras ternarias en la fecha 16. El índice es t en n=r+589824t.
// Se invierten bloques que terminan, hacia atrás, con un paso impar.
// Se cotejan al vuelo los totales del censo de Tres sitios (15-XII).
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using N = uint64_t;

constexpr N tres(int d) {return d ? 3*tres(d-1) : 1;}
constexpr N M = 589824;
constexpr int Q = 14;
constexpr int P = tres(Q);

struct Mascara {
    vector<uint8_t> marca;
    N pot[24]{1};

    Mascara():marca(P) {
        for (int i=1;i<24;++i) pot[i]=3*pot[i-1];
    }

    void sitio(N r,N x,int k,int e,int t,int d,int sello) {
        // y=x+2^k 3^e a. El mismo a da n=r+589824(t+3^d a).
        assert(e>=0 && (e==0 || d==0) && d<=Q && k<=41);
        const N escala=pot[e]<<k;
        assert((escala>>k)==pot[e] && 0<x && x<escala);
        N n=r+M*t;
        if (escala<=M*pot[d]) {
            if (x<n) {
                for (int b=t;b<P;b+=pot[d]) marca[b]|=sello;
                return;
            }
            assert(escala==M*pot[d]);
        }
        if (d==Q || (e && x%3==0)) return;
        // Si se termina en d=14, bastan k'<=41, máximo con
        // 2^k' < 2^16 3^16. Quedan e+14-d impares potenciales.
        // Cada par consume uno del presupuesto restante.
        int ultimo=41-k-(e+Q-d)+1;
        for (int a=1;a<=ultimo;++a) {
            if (e) {
                N v=x<<a;
                if (v%3==1) sitio(r,(v-1)/3,k+a,e-1,0,0,sello);
            } else {
                N y=x;
                int p=0;
                for (; (y<<a)%3!=1; ++p) y+=escala;
                assert(p<3);
                sitio(r,((y<<a)-1)/3,k+a,0,t+p*pot[d],d+1,sello);
            }
        }
    }

    void fila(int r,int libres,int n0,int n1,int n2,int q,ostream& out) {
        fill(marca.begin(),marca.end(),0);
        N x=r;
        int w=0;
        for (int j=0;j<16;++j) {
            w+=x%2;
            x=x%2 ? (3*x+1)/2 : x/2;
        }
        assert(w>=11 && w<=16 && x%3);
        sitio(r,r,16,2,0,0,1);
        sitio(r,3*r+2,16,3,0,0,1);
        sitio(r,x,0,w+2,0,0,2);
        sitio(r,x/3,0,w+1,0,0,4);
        sitio(r,3*x+x%3,0,w+3,0,0,8);
        // Entre las que sobreviven a la regla anterior quedan tres estados.
        // 0=ningún lado accesible, 1=sólo el izquierdo, 2=sólo el derecho.
        vector<array<int,3>> tabla(pot[q]);
        int a=0,b=0,c=0;
        for (int i=0;i<P;i+=pot[q]) {
            for (int j=0;j<int(pot[q]);++j) {
                int u=marca[i+j];
                if (u&1) ++a;
                else if (u&2) ++b;
                else if (u==12) ++c;
                else ++tabla[j][u>>2];
            }
        }
        assert(a==n0 && b==n1 && c==n2);
        out<<r<<" "<<libres;
        for (auto t:tabla) for (int n:t) out<<" "<<n;
        out<<"\n";
    }
};

struct Datos {int r,l,a,b,c;};
int main(int argc,char** argv) {
    if (argc!=5) return 1;
    ifstream f(argv[1]);
    ofstream out(argv[2]);
    out.exceptions(ios::failbit|ios::badbit);
    int q=stoi(argv[3]), cantidad=stoi(argv[4]);
    assert(q>=2 && q<=Q && cantidad>0 && cantidad<=6800);
    vector<Datos> padres;
    Datos t;
    while (f>>t.r>>t.l>>t.a>>t.b>>t.c) padres.push_back(t);
    assert(f.eof() && padres.size()==6800);
    Mascara m;
    for (int i=0;i<cantidad;++i) {
        auto v=padres[i];
        m.fila(v.r,v.l,v.a,v.b,v.c,q,out);
        if ((i+1)%500==0) cerr<<i+1<<endl;
    }
    out.close();
}
