// Dos recorridos que se encuentran en fecha 68. Se aplica la tabla
// del vecino a los prefijos y los controles de ganancia en ambas partes.
// Los enteros de seis palabras alcanzan hasta 2^373 inclusive.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>

using N=std::uint64_t;
using A=__uint128_t;
using namespace std;

struct Entero {
    array<N,6> v{};
    void agrega(const Entero& otro, N factor) {
        A a=0;
        for (int i=0;i<6;++i) {
            a+=A(factor)*otro.v[i]+v[i];
            v[i]=N(a);
            a>>=64;
        }
        assert(a==0);
    }
    string texto() const {
        Entero u=*this;
        string s;
        bool sigue;
        do {
            A r=0;
            sigue=false;
            for (int i=5;i>=0;--i) {
                r=(r<<64)+u.v[i];
                u.v[i]=N(r/10);
                r%=10;
                sigue|=u.v[i]!=0;
            }
            s.push_back(char('0'+r));
        } while(sigue);
        reverse(s.begin(),s.end());
        return s;
    }
};
inline Entero suma(const Entero& a,const Entero& b) {
    Entero t;
    A c=0;
    for (int i=0;i<6;++i) {
        c+=A(a.v[i])+b.v[i];
        t.v[i]=N(c);
        c>>=64;
    }
    return t;
}

struct Ganancia { int p=0,l=0; };
array<N,20> tres;

vector<Ganancia> maximos(int k) {
    vector<Ganancia> g(1);
    for (int h=1;h<=k;++h) {
        vector<Ganancia> t(tres[h]);
        for (N z=0;z<tres[h];++z) {
            if (z%3==0) continue;
            N x=z;
            for (int l=1;(N(1)<<l)<tres[h];++l) {
                if (x%3==2) {
                    auto a=g[(2*x-1)/3%tres[h-1]];
                    Ganancia b={a.p+1,a.l+l},c=t[z];
                    if ((tres[b.p]<<c.l)>(tres[c.p]<<b.l)) t[z]=b;
                }
                x=x*2%tres[h];
            }
        }
        g.swap(t);
    }
    return g;
}
int suelo(int j) {
    return j>0 ? j*4961/7863 : -1-(-j*4961/7863);
}
int limite(int j,Ganancia a) {return a.p+suelo(j-a.l);}
int indice(int z) {return z-z/3-1;}

struct Prueba {
    int par,impar;
    Ganancia origen,izq,der,uno;
};
struct Borde {
    int corte,izq,der,uno;
    int avisos(int w) const {return int(w<=izq)+2*int(w<=der);}
};
Borde bordes(int j,const Prueba& p) {
    return {limite(j,p.origen),limite(j+1,p.izq),
            limite(j,p.der)-1,limite(j,p.uno)-1};
}
vector<Prueba> estados(int k) {
    int M=tres[k];
    auto g=maximos(k),h=maximos(k+1);
    vector<Prueba> t(M);
    for (int z=1;z<M;++z) if (z%3) {
        int par=(z%2 ? z+M : z)/2;
        int impar=((3*z+1+(z%2 ? 0 : M))/2)%M;
        int mitad=(z%2 ? z-1 : z-1+M)/2;
        t[z]={par,impar,g[z],g[mitad],h[3*z+2],h[3*z+1]};
    }
    return t;
}

using Celda=array<array<Entero,5>,2>;
using Fila=vector<Celda>;

// Un aviso 1 o 2 se conserva en una racha de unos. Su primer cero lo
// convierte en 3 o 4, que prohíbe el próximo cero o uno respectivamente.
void retrocede(vector<Fila>& filas, const vector<Prueba>& t, int H,int techo,int J,int hilos,
               bool precargado=false) {
    int M=int(t.size());
    int total=M/3*2;
    Fila nueva(total);
    // En la extensión opcional ya están cargadas las respuestas en H.
    for (int j=H-int(precargado);j>=J;--j) {
        int c=suelo(j)+1, maximo=min(j,techo);
        int siguiente=suelo(j+1)+1;
        if (j<techo && j<H) Fila().swap(filas[j+2]);
        vector<Borde> tabla(M);
        for (int z=1;z<M;++z) if (z%3) tabla[z]=bordes(j,t[z]);
        for (int w=c;w<=maximo;++w) {
            if (filas[w].empty()) filas[w].resize(total);
            if (j==H) {
                Entero uno;
                uno.v[0]=1;
                for (int z=1;z<M;++z) if (z%3 && w>tabla[z].corte)
                    for (auto& grupo:filas[w][indice(z)]) grupo.fill(uno);
                continue;
            }
            const Fila& igual=filas[w];
            const Fila& mas=filas[min(w+1,techo)];
            #pragma omp parallel for num_threads(hilos) schedule(static)
            for (int i=0;i<total;++i) {
                int z=i+i/2+1;
                const auto& b=tabla[z];
                auto& destino=nueva[i];
                if (w<=b.corte) { destino={}; continue; }
                int fs=b.avisos(w);
                for (int p=0;p<2;++p) {
                    bool exige=p || w==c;
                    bool pos=exige && i%2==1;
                    bool par=w>=siguiente && !(exige && !pos);
                    const auto& a=igual[indice(t[z].par)][pos];
                    const auto& l=mas[indice(t[z].impar)][pos];
                    for (int modo=0;modo<5;++modo) {
                        int g=fs|(modo<3 ? modo : 0);
                        bool si=w>b.uno && g!=3 && modo!=4;
                        bool no=par && modo!=3;
                        int cero=modo==1 ? 3 : modo==2 ? 4 : 0;
                        if (si && no) destino[p][modo]=suma(a[cero],l[g]);
                        else if (si) destino[p][modo]=l[g];
                        else if (no) destino[p][modo]=a[cero];
                        else destino[p][modo]={};
                    }
                }
            }
            filas[w].swap(nueva);
        }
    }
}

struct Clave {
    int w,z,n,p,m;
    N valor(N M) const {return (((w*M+z)*128+n)*2+p)*5+m;}
    static Clave leer(N a,N M) {
        return {int(a/1280/M),int(a/1280%M),int(a/10%128),int(a/5%2),int(a%5)};
    }
};

using Cuenta=unordered_map<N,N>;
Cuenta prolongar_prefijos(const vector<Prueba>& t,const vector<array<int,2>>& tabla,
                          int J,Cuenta capa,int desde,bool soltar=true) {
    int M=int(t.size());
    for (int j=desde;j<J;++j) {
        Cuenta sig;
        sig.reserve(capa.size()*2);
        int c=suelo(j)+1;
        for (auto [llave,v]:capa) {
            auto [w,z,n,p,m]=Clave::leer(llave,M);
            assert(w>=c && z%3!=0);
            auto b=bordes(j,t[z]);
            if (w<=b.corte) continue;
            bool exige=p || w==c;
            int pos=exige && z%3==2;
            auto agregar=[&](int bit,int resto,int modo) {
                int id=tabla[n][bit];
                if (id==1) return;
                if (soltar && j==J-1) id=0;
                sig[Clave{w+bit,resto,id,pos,modo}.valor(M)]+=v;
            };
            if (w>suelo(j+1) && !(exige && !pos) && m!=3)
                agregar(0,t[z].par,m==1 ? 3 : m==2 ? 4 : 0);
            int g=b.avisos(w)|(m<3 ? m : 0);
            if (w>b.uno && m!=4 && g!=3) agregar(1,t[z].impar,g);
        }
        capa.swap(sig);
    }
    return capa;
}

Cuenta prefijos(const vector<Prueba>& t,const vector<array<int,2>>& tabla,int J) {
    int M=int(t.size());
    Cuenta capa;
    capa[Clave{16,M-1,2,0,0}.valor(M)]=1;
    return prolongar_prefijos(t,tabla,J,move(capa),16);
}

#ifndef ALTURA_COMO_BIBLIOTECA
int main(int argc,char** argv) {
    assert(argc==5);
    int k=stoi(argv[1]),J=stoi(argv[2]),H=stoi(argv[3]),hilos=stoi(argv[4]);
    assert(1<=k && k<=10 && 17<=J && J<=68 && J<=H && H<=389 && 1<=hilos && hilos<=12);
    tres[0]=1;
    for (int i=1;i<20;++i) tres[i]=tres[i-1]*3;
    int n;
    cin>>n;
    assert(n==92);
    vector<array<int,2>> tabla(n);
    for (auto& a:tabla) {
        int p,q,r;
        cin>>p>>q>>r>>a[0]>>a[1];
        assert(cin && 0<=a[0] && a[0]<n && 0<=a[1] && a[1]<n);
    }
    auto pruebas=estados(k);
    auto inicio=prefijos(pruebas,tabla,J);
    int techo=suelo(H+1)+k+1;
    vector<Fila> filas(H+2);
    retrocede(filas,pruebas,H,techo,J,hilos);
    N total=0;
    Entero resultado;
    for (auto [llave,v]:inicio) {
        auto [w,z,id,p,m]=Clave::leer(llave,tres[k]);
        assert(id==0);
        total+=v;
        resultado.agrega(filas[min(w,techo)][indice(z)][p][m],v);
    }
    cout<<k<<','<<J<<','<<H<<','<<inicio.size()<<','<<total<<','<<resultado.texto()<<'\n';
}
#endif
