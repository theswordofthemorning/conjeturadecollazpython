// Codex B. Dos contadores y un byte, F4-324. Ventana de alturas predefinida.
// Dejar sin más verificaciones una salida por arriba, respetando el signo.
// Base 2^64, la numeración de las variantes es la de CodexBQuince.
#include "quince16.hpp"
#include <gmpxx.h>
#include <memory>
#include <cstring>

namespace Franja {
using namespace std;

int ancho;
inline int corteRegla(int w,int z,int s){return corte[K[w]][z].regla(s);}
using Byte=uint8_t;
using Larga=__int128_t;
int alto(int j){return min({255,j,piso(j)+ancho});}

struct Fila {
    int w=-1,k=0,n=0,l=0,m=0,mod=0;
    vector<int> donde;
    vector<U> pares;
    vector<Byte> doble;
    void abrir(int peso){
        assert(w==-1);
        w=peso;k=K[w];m=tres[min(k,tope)];n=2*(m/3);mod=tres[k];
        int minimo=max(w,((w-ancho)*P+Q-1)/Q);
        l=(H-minimo)/64+1;
        assert(15<=w&&w<=255&&1<=l&&l<=6);
        donde.assign(n+1,1);
        if(k>tope)marcar(w,donde);
        int t=0;
        for(int i=0;i<=n;i++){
            int a=donde[i];
            donde[i]=t;
            t+=a;
        }
        pares.assign(size_t(2)*l*donde[n],0);
        doble.assign(donde[n],0);
    }
    size_t tam() const {
        return pares.size()*8+donde.size()*4+doble.size();
    }
    U* ptr(int i){return pares.data()+2*i*l;}
    int sitio(int q) const {
        int i=coord(q%m);
        return donde[i]+(q/m)%(donde[i+1]-donde[i]);
    }
    void escribir(ofstream& f){
        int h[]={w,l,n,mod,donde[n]};
        f.write(reinterpret_cast<char*>(h),sizeof(h));
        f.write(reinterpret_cast<char*>(donde.data()),4*donde.size());
        f.write(reinterpret_cast<char*>(doble.data()),doble.size());
        f.write(reinterpret_cast<char*>(pares.data()),8*pares.size());
        assert(f);
    }
    void soltar(){*this=Fila{};}
};
Fila fila[256];

inline void unir(U* dest,const U* a,const U* b,int l,int h,int resto=0){
    Larga c=-resto;
    for(int i=0;i<h;i++){
        c+=Larga(a[i])+b[i];
        dest[i]=U(c);
        c>>=64;
    }
    if(l!=h){
        assert(l==h+1);
        c+=a[h];
        dest[h]=U(c);
        c>>=64;
    }
    assert(c==0);
}
// Si un estado consume el signo, cada veto deja una sola hija.
// Sumar sus dos opciones y descontar la intersección reconstruye D.
inline void leer(U* dest,int l,const U* x,int d,int largo,int fl,int e){
    if(fl==0)unir(dest,x,x+d,largo,largo,e);
    else if(fl==3)fill_n(dest,largo,0);
    else copy_n(x+(fl-1)*d,largo,dest);
    if(l>largo)dest[largo]=0;
}

bool terminal(int j,int w,int z,int f){
    int s=fuerza(j,w);
    if(f==3||s<=0)return false;
    int r=corteRegla(w,z,s);
    if(r&1)return false;
    if(j==392)return true;
    f|=(s<=P);
    if(f==3)return false;
    for(int b:{0,1}){
        if((!b&&s<=Q)||(b&&(r&2)))continue;
        if(z%3==1&&(f&(1<<b)))continue;
        int g=z%3==1?0:f;
        if(b)g|=r>>2;
        int a=b?3*z+1:z,m=tres[K[w+b]];
        int y=((a+(a%2)*m)/2)%m;
        if(terminal(j+1,w+b,y,g))return true;
    }
    return false;
}

void comenzar(int hilos){
    for(int w=piso(H)+1;w<=alto(H);w++){
        auto& a=fila[w];a.abrir(w);
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for(int i=0;i<a.n;i++){
            int t=a.donde[i+1]-a.donde[i];
            for(int h=0;h<a.mod/a.m;h++){
                int z=U(centro(i)+h*a.m)*mitad[H]%a.mod;
                int sitio=a.donde[i]+h%t;
                U* d=a.ptr(sitio);
                int u=terminal(H,w,z,0),l=terminal(H,w,z,1),r=terminal(H,w,z,2);
                assert(u==(l||r));
                int e=l+r-u;
                if(h>=t)assert(d[0]==U(l)&&d[a.l]==U(r)&&a.doble[sitio]==e);
                d[0]=l;d[a.l]=r;a.doble[sitio]=e;
            }
        }
    }
}

template<bool lejos,bool fuera>
void paso(int j,Fila& a,Fila& b){
    const int l=a.l,d=fuera?l:b.l;
    const int L=min(l,(H-j)/64+1),D=min(L,d);
    const int s=fuerza(j,a.w);
    const int r0=fuera?0:coord(dos[j]%b.mod);
    const int factor=mitad[j];
    assert(0<s&&D<=L&&D+1>=L);
    U frontera[12]={};
    int amb=0;
    if(fuera){
        // El hijo impar tiene resto 2, con H-j-1 lecturas por delante.
        int t=H-j-1;
        frontera[0]=1;
        if(t>0)frontera[(t-1)/64]+=U(1)<<((t-1)%64);
        copy_n(frontera,l,frontera+l);
        amb=min(2,t+1);
    }
    #pragma omp for schedule(static)
    for(int i=0;i<a.n;++i){
        int q=centro(i);
        int base=0,p=0,op=1;
        if(!fuera){
            int r=r0+2*q;
            while(r>=b.n){r-=b.n;p++;}
            base=b.donde[r];
            op=b.donde[r+1]-base;
        }
        bool consume=i%2==j%2;
        for(int h=0,id=a.donde[i];id<a.donde[i+1];id++,h++){
            int otro=base+(op==1?0:(p+3*h)%op);
            const U* y=fuera?frontera:b.ptr(otro);
            int ey=fuera?amb:b.doble[otro];
            U* x=a.ptr(id);
            int ex=a.doble[id];
            if(lejos){
                if(consume){
                    unir(x+l,x,x+l,L,L,ex);
                    unir(x,y,y+d,D,D,ey);
                    if(D<L)x[D]=0;
                    a.doble[id]=0;
                }else{
                    unir(x,x,y,L,D);
                    unir(x+l,x+l,y+d,L,D);
                    assert(ex+ey<=2);
                    a.doble[id]=ex+ey;
                }
                continue;
            }
            int z=U(q+h*a.m)*factor%a.mod;
            int g=corteRegla(a.w,z,s);
            bool par=s>Q&&!(g&1),impar=!(g&3);
            int baja=(s<=P),alta=baja|(g>>2);
            if(consume){
                if(par&&!baja)unir(x+l,x,x+l,L,L,ex);
                else fill_n(x+l,L,0);
                leer(x,L,y,d,D,impar?g>>2:3,ey);
                a.doble[id]=0;
            }else{
                int e=0;
                if(par&&!baja)e+=ex;
                if(impar&&!alta)e+=ey;
                assert(e<=2);
                a.doble[id]=e;
                for(int f=1;f<=2;f++){
                    bool iz=par&&((f|baja)!=3);
                    bool der=impar&&((f|alta)!=3);
                    U* dest=x+(f-1)*l;
                    const U* src=y+(f-1)*d;
                    if(!iz){
                        if(der){copy_n(src,D,dest);if(D<L)dest[D]=0;}
                        else fill_n(dest,L,0);
                    }else if(der)unir(dest,dest,src,L,D);
                }
            }
        }
    }
}

void atras(int j,int hilos){
    int a=piso(j)+1,b=alto(j);
    if(fila[a].w<0)fila[a].abrir(a);
    #pragma omp parallel num_threads(hilos)
    for(int w=a;w<=b;w++){
        auto& x=fila[w];
        assert(x.w==w);
        if(w>=alto(j+1)){
            assert(w==alto(j+1)&&fuerza(j,w)>P+17*(P-Q));
            paso<true,true>(j,x,x);
        }else{
            auto& y=fila[w+1];
            assert(y.w==w+1);
            if(fuerza(j,w)>P+17*(P-Q))paso<true,false>(j,x,y);
            else paso<false,false>(j,x,y);
        }
    }
    if(alto(j+1)>b)fila[b+1].soltar();
}

string leerConsulta(int j,int w,int z,int f){
    auto& a=fila[w];
    assert(a.w==w&&z%3&&z<a.mod&&f>=0&&f<=9);
    int fl=f/2;
    assert(!fl||(fl<=2)==(z%3==2));
    int g=(f&1)|(fl?1+(fl-1)%2:0);
    int id=a.sitio(U(dos[j])*z%a.mod);
    U t[6]={};
    leer(t,a.l,a.ptr(id),a.l,a.l,g,a.doble[id]);
    mpz_class v;
    mpz_import(v.get_mpz_t(),a.l,-1,8,0,0,t);
    return v.get_str();
}

int ejecutar(int argc,char** argv){
    assert(argc==5);
    ancho=stoi(argv[1]);
    int hilos=stoi(argv[2]);
    assert(20<=ancho&&ancho<=44&&1<=hilos&&hilos<=9);
    int i,w,z,f;
    ifstream in(argv[3]);
    vector<array<int,3>> preguntas[390];
    while(in>>i>>w>>z>>f){
        assert(23<=i&&i<=49&&w>piso(i)&&w<=alto(i));
        preguntas[i].push_back({w,z,f});
    }
    assert(in.eof());
    double t=omp_get_wtime();
    construir(16,14,hilos);
    comenzar(hilos);
    for(int j=388;j>=23;--j){
        atras(j,hilos);
        if(j%10==0||j==49||j==23){
            size_t n=0,bytes=0;
            for(auto& a:fila){n+=a.doble.size();bytes+=a.tam();}
            cerr<<"fecha "<<j<<" entradas "<<n<<" MB "<<bytes/1000000
                <<" segundos "<<int(omp_get_wtime()-t)<<'\n';
        }
        if(j==49){
            ofstream salida(argv[4],ios::binary);
            for(int w=piso(49)+1;w<=49;w++)fila[w].escribir(salida);
            salida.close();assert(salida);
        }
        for(auto [w,z,f]:preguntas[j])
            cout<<j<<' '<<w<<' '<<z<<' '<<f<<' '<<leerConsulta(j,w,z,f)<<'\n';
    }
    return 0;
}
}
int main(int argc,char**argv){return Franja::ejecutar(argc,argv);}
