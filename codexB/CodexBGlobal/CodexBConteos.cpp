// Codex B, diciembre de 2026. Recuentos enteros para CodexBGlobal.md.
// Uso en un directorio de trabajo local. No requiere los archivos de Astra.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

namespace {
using namespace std;
using N = mpz_class;
using Limb = mp_limb_t;
using A = __uint128_t;
using I = __int128_t;
#ifdef CODEXB_CORTO
constexpr int J=28, W=19, inicial=16, H=7, corte=inicial+H;
constexpr int S=64, K=5*S/8, U=16, B=16*U;
#else
constexpr int J=389, W=248, inicial=16, H=26, corte=inicial+H;
constexpr int S=32768, K=5*S/8, U=1024, B=16*U;
#endif
constexpr int L=6, M=J+16;
static_assert(GMP_NUMB_BITS==64 && L*64 > J-inicial);
static_assert(corte<=42);
using Fila=vector<Limb>;
N pot[M];
I tres[45];
int piso[M];

void preparar(){
    pot[0]=1;
    for(int i=1;i<M;i++) pot[i]=pot[i-1]*3;
    tres[0]=1;
    for(int i=1;i<45;i++) tres[i]=tres[i-1]*3;
    for(int i=0;i<=J;i++) while(pot[piso[i]]<=(N(1)<<i)) piso[i]++;
}

int precio(int j,int w,int s,bool arriba){
    N a=N(s)<<j;
    if(arriba) a+=pot[w]-1;
    a/=pot[w];
    assert(a.fits_sint_p());
    return a.get_si();
}

N numero(const Limb* p){
    N z;
    mpz_import(z.get_mpz_t(),L,-1,sizeof(Limb),0,0,p);
    return z;
}

N entero(A e){
    return (N(static_cast<unsigned long>(e>>64))<<64)+static_cast<unsigned long>(e);
}

// Cada coeficiente ocupa 384 bits. La suma está acotada por 2^373.
// No hay acarreo de un coeficiente al siguiente.
void suma(Fila &t,const Fila *a,const Fila *b,int k){
    assert(k>=0);
    const size_t n=t.size(), m=min(n,size_t(L)*k);
    if(a) copy_n(a->begin(),m,t.begin()); else fill_n(t.begin(),m,0UL);
    if(n==m) return;
    assert(b);
    if(a){
        const Limb carry=mpn_add_n(t.data()+m,a->data()+m,b->data(),n-m);
        assert(!carry);
    } else copy_n(b->begin(),n-m,t.begin()+m);
}

struct Cdf {
    array<Fila,M> datos;
    N valor(int w,int e) const{
        assert(w>=0 && w<M && 0<=e && size_t(e*L)<datos[w].size());
        return numero(datos[w].data()+e*L);
    }
};

// Tabla acumulada de sufijos con presupuesto 0,...,k y total separado.
// Se escribe de abajo arriba en el peso. La fila w+1 aún está intacta.
void sufijos(bool signo,bool techo,Cdf& destino){
    const int minimo=signo?inicial:corte, k=signo?B:K, s=signo?U:S;
    const int estados=signo?4:1;
    const size_t largo=(k+1)*L;
    array<Cdf,4> a;
    N tot[4][M];
    array<Fila,4> temporal;
    for(int c=0;c<estados;c++){
        temporal[c].resize(largo);
        for(int w=piso[J];w<=J+10;w++){
            auto &u=a[c].datos[w];
            u.resize(largo);
            if(w>=W){
                tot[c][w]=1;
                for(int i=0;i<=k;i++) u[i*L]=1;
            }
        }
    }
    for(int j=J-1;j>=minimo;--j){
        const int desde=(j==inicial?10:piso[j]);
        for(int w=desde;w<=j+10;w++){
            assert(w+1>=piso[j+1]);
            const int costo=precio(j,w,s,techo);
            N cuenta[4];
            for(int c=0;c<estados;c++){
                // 0,1 para residuo 2 y 2,3 para residuo 1. El bit bajo es el aviso.
                const bool uno=c>=2, aviso=signo && ((c&1) || w==piso[j]);
                const int u=(!uno && aviso), v=(signo && !uno?2+u:0);
                const bool par=w>=piso[j+1] && !(uno && aviso);
                suma(temporal[c],&a[u].datos[w+1],&a[v].datos[w],par?costo:k+1);
                cuenta[c]=tot[u][w+1];
                if(par) cuenta[c]+=tot[v][w];
            }
            for(int c=0;c<estados;c++){
                swap(a[c].datos[w],temporal[c]);
                temporal[c].resize(largo);
                tot[c][w]=cuenta[c];
            }
        }
        for(int c=0;c<estados;c++) Fila{}.swap(a[c].datos[j+11]);
    }
    if(!signo) {
        destino=move(a[0]);
        return;
    }
    // Binario de trabajo local, palabras de 64 bits en orden nativo.
    ofstream f("CodexBCdf.bin",ios::binary);
    for(int c:{0,2}) for(int w=10;w<=26;w++){
        const auto& p=a[c].datos[w];
        assert(p.size()==largo && numero(p.data()+k*L)<=tot[c][w]);
        f.write(reinterpret_cast<const char*>(p.data()),largo*sizeof(Limb));
        Limb fin[L]={};
        size_t n=0;
        mpz_export(fin,&n,-1,sizeof(Limb),0,0,tot[c][w].get_mpz_t());
        assert(n<=L);
        f.write(reinterpret_cast<const char*>(fin),sizeof fin);
    }
    f.close();
    assert(f);
}

Cdf inf,sup;
struct Rival {
    int w;
    I a, delta;
};
struct Grupo {
    array<Rival,6> rivales{};
    int n=0;
};
struct Momentos {
    unsigned long n=0, suma=0;
};
Momentos prefijos[corte+1][corte+1];
vector<vector<unsigned long>> hist(corte+1,vector<unsigned long>(K+1));
N bruta, riesgo, neta;
unsigned long positivos=0;
int escala(I a,int w,bool techo){
    assert(a>=0 && a*8<=tres[w]*5);
    return int((a*S+(techo?tres[w]-1:0))/tres[w]);
}

// a=3^w E. En y, w es el peso efectivo y la energía comienza en 16.
// Se recalcula delta directamente a partir de los dos numeradores.
bool recorrido(int j,int w,I a,const Grupo& grupo){
    if(w<piso[j] || a*8>5*tres[w]) return false;
    bool util=false;
    if(j==corte){
        N x=inf.valor(w,K-escala(a,w,true)), y=0;
        for(int h=0;h<grupo.n;h++){
            const auto& v=grupo.rivales[h];
            y+=sup.valor(v.w,K-escala(v.a,v.w,false));
        }
        bruta+=x;
        riesgo+=y;
        if(x>y){
            neta+=x-y;
            positivos++;
            util=true;
        }
    } else {
        for(int bit=0;bit<2;bit++){
            const int wx=w+bit;
            const I ax=bit?3*a:a+(I(1)<<j);
            if(wx<piso[j+1] || ax*8>5*tres[wx]) continue;
            Grupo nuevo;
            bool dentro=true;
            for(int h=0;h<grupo.n;h++){
                const auto &v=grupo.rivales[h];
                const bool b=(v.delta+bit)%2!=0;
                const int wy=v.w+b;
                const I ay=b?3*v.a:v.a+(I(1)<<j);
                if(wy<piso[j+1] || ay*8>5*tres[wy]) continue;
                const int g=wx-wy;
                const I t=tres[max(0,-g)]*ax-tres[max(0,g)]*ay;
                const I m=I(1)<<(j+1);
                assert(t%m==0);
                const I d=t/m;
                if(g<=0 && 0<=d && d<(I(1)<<-g)){dentro=false;break;}
                bool visto=false;
                for(int l=0;l<nuevo.n;l++){
                    const auto& z=nuevo.rivales[l];
                    if(z.w==wy && z.a==ay) visto=true;
                }
                if(!visto) nuevo.rivales[nuevo.n++]={wy,ay,d};
            }
            if(dentro && recorrido(j+1,wx,ax,nuevo)) util=true;
        }
    }
    // Sólo se necesitarán prefijos de hojas con contribución positiva.
    if(util){
        const int e=escala(a,w,false);
        prefijos[j][w].n++;
        prefijos[j][w].suma+=e;
        if(j==corte) hist[w][e]++;
    }
    return util;
}

void momentos(ostream& f,int j,int w,const Fila& a){
    A c[L]={}, e[L]={};
    for(int i=0;i<=K;i++){
        for(int l=0;l<L;l++){
            auto v=a[i*L+l];
            c[l]+=v;
            e[l]+=A(i)*v;
        }
    }
    N n, suma;
    for(int l=L-1;l>=0;l--){
        n<<=64; n+=entero(c[l]);
        suma<<=64; suma+=entero(e[l]);
    }
    assert(n<=(N(1)<<(j-inicial)) && suma<=K*n);
    if(n>0) f<<j<<' '<<w<<' '<<n<<' '<<suma<<'\n';
}

void prefijos_largos(){
    array<Fila,M> a;
    Fila temp((K+1)*L);
    ofstream f("CodexBPrefijos.txt");
    for(int j=inicial;j<=corte;j++) for(int w=piso[j];w<=j;w++){
        const auto t=prefijos[j][w];
        if(t.n) f<<j<<' '<<w<<' '<<t.n<<' '<<t.suma<<'\n';
        if(j==corte){
            a[w].resize(temp.size());
            for(int e=0;e<=K;e++) a[w][e*L]=hist[w][e];
        }
    }
    // Hacia delante se recorre el peso en sentido descendente.
    for(int j=corte;j<J;j++){
        for(int w=j+1;w>=piso[j+1];w--){
            const int t=w>j?K+1:precio(j,w,S,false);
            suma(temp,w-1<piso[j]?nullptr:&a[w-1],&a[w],t);
            a[w].swap(temp);
            temp.resize((K+1)*L);
        }
        for(int w=piso[j+1];w<=j+1;w++) momentos(f,j+1,w,a[w]);
    }
    f.close();
    assert(f);
}
} // namespace

int main(int argc,char** argv){
    assert(argc==2);
    preparar();
    string modo=argv[1];
    if(modo=="signos"){
        sufijos(true,false,sup);
        cout<<"signos "<<U<<' '<<B<<endl;
    } else {
        assert(modo=="base");
        sufijos(false,true,inf);
        sufijos(false,false,sup);
        Grupo grupo;
        for(int g=1;g<=6;g++) grupo.rivales[grupo.n++]={16-g,0,0};
        recorrido(16,16,0,grupo);
        cout<<"prefijos "<<positivos<<"\nbruta "<<bruta<<"\nriesgo "<<riesgo
            <<"\nneta "<<neta<<endl;
        prefijos_largos();
        cout<<"escala "<<S<<' '<<K<<endl;
    }
}
