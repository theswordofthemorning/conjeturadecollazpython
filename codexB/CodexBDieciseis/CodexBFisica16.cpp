// Codex B. Dieciséis tritos por inversión de palabras, sin normalizar.
// Dos cuentas en base 2^32, seguidas del cardinal de la intersección.
// Se unen restos al comprobar que tienen idénticas las tres salidas.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"
#include <cstring>
#include <memory>
#include <sys/mman.h>
#include <unistd.h>

namespace Fisica16 {
using namespace PalabrasSigno;
constexpr int bajo=4782969;
int ancho;
int inferior(int j){return j*4961/7863+1;}
int superior(int j){return min({255,j,inferior(j)+ancho-1});}

struct Banda {
    int n=0,h=0,usados=0,cap=0,altura=0,extra=0;
    unique_ptr<int[]> variantes;
    unique_ptr<U[]> normal,mas;
    void crear(int w){
        n=2*(min(bajo,modulo[w])/3);
        int desde=w;
        while((desde*4961)/7863+ancho<w)++desde;
        h=(389-desde)/32+1;
        assert(1<=h&&h<=12);
        altura=max(1,modulo[w]/bajo);
        assert(altura==1 || altura==3 || altura==9);
        int total=n*(2*h+1);
        if(total>cap){
            cap=total;
            normal.reset(new U[cap]);
        }
        if(altura>1){
            if(!variantes)variantes.reset(new int[n]);
            if(2*total>extra){
                extra=2*total;
                mas.reset(new U[extra]);
            }
        }
        usados=0;
    }
    void compactar(){
        static const uintptr_t pag=uintptr_t(sysconf(_SC_PAGESIZE));
        if(!mas)return;
        uintptr_t p=reinterpret_cast<uintptr_t>(mas.get()+usados*(2*h+1));
        uintptr_t q=reinterpret_cast<uintptr_t>(mas.get()+extra);
        p=(p+pag-1)/pag*pag;
        q=q/pag*pag;
        if(q>p+64*pag)assert(madvise(reinterpret_cast<void*>(p),q-p,MADV_DONTNEED)==0);
    }
    U* principal(int i){return normal.get()+(2*h+1)*i;}
    int orden(int z) const {
        if(altura<2)return 1;
        int x=variantes[iresto(z%bajo)];
        return x<0?1:(x&1?9:3);
    }
    U* leerZ(int z){
        int i=iresto(z);
        if(i<n)return principal(i);
        int d=i/n;
        i-=d*n;
        int x=variantes[i];
        if(x<0)return principal(i);
        if(!(x&1))d%=3;
        return d?mas.get()+(2*h+1)*((x>>1)+d-1):principal(i);
    }
    void terminar(int i,U* otras,int num){
        const int t=2*h+1;
        if(num==9){
            num=3;
            for(int d=3;d<9;++d)
                if(memcmp(d%3?otras+(d%3-1)*t:principal(i),otras+(d-1)*t,t*sizeof(U))){
                    num=9;
                    break;
                }
        }
        if(num==3&&!memcmp(principal(i),otras,t*sizeof(U))&&
           !memcmp(principal(i),otras+t,t*sizeof(U)))num=1;
        if(num==1){variantes[i]=-1;return;}
        int id;
        #pragma omp atomic capture
        {id=usados;usados+=num-1;}
        assert((id+num-1)*t<=extra);
        copy_n(otras,t*(num-1),mas.get()+t*id);
        variantes[i]=2*id+(num==9);
    }
    void guardar(ofstream& s,int w){
        int datos[]={w,n,h,usados};
        assert(altura==9&&n==2*bajo/3);
        s.write(reinterpret_cast<char*>(datos),sizeof(datos));
        s.write(reinterpret_cast<char*>(variantes.get()),n*sizeof(int));
        s.write(reinterpret_cast<char*>(normal.get()),n*(2*h+1)*sizeof(U));
        s.write(reinterpret_cast<char*>(mas.get()),usados*(2*h+1)*sizeof(U));
        assert(s);
    }
};
Banda filas[W+1],tmp;

void iniciar(int hilos){
    for(int w=inferior(H);w<=superior(H);w++){
        auto& a=filas[w];a.crear(w);
        #pragma omp parallel for schedule(static) num_threads(hilos)
        for(int i=0;i<a.n;++i){
            U otras[200];
            for(int d=0;d<a.altura;d++){
                U* r=d?otras+(d-1)*(2*a.h+1):a.principal(i);
                fill_n(r,2*a.h+1,0);
                int z=i/2*3+i%2+1+d*bajo;
                int v[3]={};
                for(int f=0;f<3;f++)
                    for(int t=0;t<8;t++)if(final(z,w,estado(z,f),t)){
                        v[f]=1;
                        break;
                    }
                assert(v[0]==(v[1]||v[2]));
                r[0]=v[1];r[a.h]=v[2];r[2*a.h]=v[1]*v[2];
            }
            if(a.altura>1)a.terminar(i,otras,a.altura);
        }
    }
}

inline void sinVeto(const U* t,int l,U* d,int h){
    int64_t c=-int(t[l*2]);
    for(int i=0;i<l;i++){
        c+=int64_t(t[i])+t[i+l];
        d[i]=U(c);c>>=32;
    }
    assert(c==0);
    if(l<h)d[l]=0;
}
inline void combinar(int j,int w,int z,int iz,int de,bool lejos,const U* x,
                     const U* y,int h,int l,U* out){
    int a[2]={1,2},b[2]={1,2};
    if(!lejos){
        Limites t(j,w,z);
        for(int i=0;i<2;i++){
            int f=estado(z,i+1);
            a[i]=condensar(iz,t.paso(j,w,z,f,0));
            b[i]=condensar(de,t.paso(j,w,z,f,1));
        }
    }else if(z%3==1){
        sinVeto(y,l,out,h);
        sinVeto(x,h,out+h,h);
        out[2*h]=0;
        return;
    }
    int e=0;
    if(a[0]>=0&&a[1]>=0){
        assert(a[0]==1&&a[1]==2);
        e+=x[2*h];
    }
    if(b[0]>=0&&b[1]>=0){
        assert(b[0]==1&&b[1]==2);
        e+=y[2*l];
    }
    assert(e<=2);
    out[2*h]=e;
    for(int i=0;i<2;i++){
        U* d=out+h*i;
        if(a[i]<0&&b[i]<0)fill_n(d,h,0);
        else if(a[i]<0){
            if(!b[i])sinVeto(y,l,d,h);
            else{
                copy_n(y+(b[i]-1)*l,l,d);
                if(l<h)d[l]=0;
            }
        }else if(b[i]<0){
            if(!a[i])sinVeto(x,h,d,h);
            else copy_n(x+(a[i]-1)*h,h,d);
        }else{
            assert(a[i]==i+1&&b[i]==i+1);
            N c=0;
            for(int k=0;k<l;k++){
                c+=N(x[i*h+k])+y[i*l+k];d[k]=U(c);c>>=32;
            }
            if(l<h){c+=x[i*h+l];d[l]=U(c);c>>=32;}
            assert(c==0);
        }
    }
}

void avanzar(int j,int w,int hilos){
    auto& a=filas[w];
    auto& b=filas[w+1];
    if(!a.n){
        a.crear(w);
        fill_n(a.principal(0),a.n*(2*a.h+1),0);
        if(a.altura>1)fill_n(a.variantes.get(),a.n,-1);
    }
    tmp.crear(w);
    bool lejos=w>j*4961/7863+8;
    bool sale=w==superior(j+1);
    int t=2*a.h+1,l=sale?a.h:b.h;
    assert(l>0&&(a.h==l||a.h==l+1)&&(!sale||lejos));
    U libre[25]={};
    if(sale){
        int r=389-j-1;
        libre[0]=1;
        if(r)libre[(r-1)/32]+=U(1)<<((r-1)%32);
        copy_n(libre,l,libre+l);
        libre[2*l]=r?2:1;
    }
    #pragma omp parallel for schedule(static) num_threads(hilos)
    for(int i=0;i<a.n;++i){
        int z=i/2*3+i%2+1,iz=proximo(z,w,0),de=proximo(z,w,1);
        const U* y=sale?libre:b.leerZ(de);
        combinar(j,w,z,iz,de,lejos,a.leerZ(iz),y,a.h,l,tmp.principal(i));
        if(a.altura==1)continue;
        int num=a.altura;
        if(lejos){
            num=max(a.orden(iz),(!sale&&b.orden(de)==9)?3:1);
            assert(num<=a.altura);
            if(num==1){tmp.variantes[i]=-1;continue;}
        }
        U otras[200];
        for(int d=1;d<num;d++){
            int z2=z+d*bajo,in=proximo(z2,w,0),dn=proximo(z2,w,1);
            assert(d%3||dn==de);
            const U* y2=(sale||!(d%3))?y:b.leerZ(dn);
            combinar(j,w,z2,in,dn,lejos,a.leerZ(in),y2,a.h,l,otras+(d-1)*t);
        }
        tmp.terminar(i,otras,num);
    }
    tmp.compactar();
    swap(tmp,a);
}

string consulta(int w,int z,int f){
    auto& a=filas[w];
    Contador d;
    int c=condensar(z,f);
    assert(z>0&&z<modulo[w]&&z%3&&a.n);
    const U* t=a.leerZ(z);
    if(c==0)sinVeto(t,a.h,d.digitos.data(),a.h);
    if(c>0)copy_n(t+(c-1)*a.h,a.h,d.digitos.data());
    return d.decimal();
}
int calcular(int argc,char** argv){
    assert(argc==5);
    ancho=stoi(argv[1]);
    int hilos=stoi(argv[2]);
    assert(20<=ancho&&ancho<=44&&1<=hilos&&hilos<=10);
    int j,w,z,f;
    ifstream in(argv[3]);
    vector<array<int,3>> peticiones[390];
    while(in>>j>>w>>z>>f){
        assert(23<=j&&j<=49&&inferior(j)<=w&&w<=superior(j));
        peticiones[j].push_back({w,z,f});
    }
    assert(in.eof());
    double inicio=omp_get_wtime();
    preparar(16);
    for(int v=11;v<256;v++){
        cifras[v]=min(v,16);
        modulo[v]=tres[cifras[v]];
    }
    iniciar(hilos);
    for(j=H-1;j>=23;--j){
        for(w=inferior(j);w<=superior(j);++w)avanzar(j,w,hilos);
        if(superior(j+1)>superior(j))filas[superior(j+1)]=Banda{};
        if(j%10==0||j==49||j==23){
            int total=0,maximo=0;
            for(auto& r:filas){total+=r.usados;maximo=max(maximo,r.usados);}
            cerr<<"fecha "<<j<<" extras "<<total<<" máximo "<<maximo
                <<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
        }
        if(j==49){
            ofstream capa(argv[4],ios::binary);
            for(int v=inferior(49);v<=49;v++)filas[v].guardar(capa,v);
            capa.close();assert(capa);
        }
        for(auto [v,y,g]:peticiones[j])
            cout<<j<<' '<<v<<' '<<y<<' '<<g<<' '<<consulta(v,y,g)<<'\n';
    }
    return 0;
}
}
int main(int argc,char** argv){return Fisica16::calcular(argc,argv);}
