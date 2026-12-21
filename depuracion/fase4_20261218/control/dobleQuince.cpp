// Dos cuentas grandes y el tamaño de su intersección (a lo sumo dos).
// La preparación de las puertas y las reservas es la de Codex B. El
// archivo generado en el directorio temporal deja abierto el namespace.
#include "reservasQuince.h"
using S128=__int128_t;
struct Fila {
    int k=0,m=0,n=0,l=0,alto=0;
    vector<int> donde;
    vector<U> valores;
    vector<uint8_t> ambas;
    void reservar(int w,int j) {
        k=K[w];m=tres[min(k,tope)];n=2*(m/3);l=(H-j)/64+1;
        alto=tres[k];
        donde.assign(n+1,1);
        if(k>tope)marcar(w,donde);
        int d=0;
        for(int& z:donde){
            int a=z;
            z=d;
            d+=a;
        }
        valores.assign(size_t(donde[n])*2*l,0);
        ambas.assign(donde[n],0);
    }
    U* sitio(int i) {return valores.data()+2*l*i;}
    const U* sitio(int i) const {return valores.data()+2*l*i;}
    size_t bytes() const {
        return donde.size()*4+valores.size()*8+ambas.size();
    }
};
Fila filas[W+1];

void inicializar(int h) {
    for(int w=piso(H)+1;w<=W;w++){
        auto& f=filas[w];
        f.reservar(w,H);
        #pragma omp parallel for num_threads(h)
        for(int i=0;i<f.n;++i){
            int pos=f.donde[i],r=f.donde[i+1]-pos;
            for(int b=0;b<f.alto/f.m;b++){
                int z=int(U(centro(i)+b*f.m)*mitad[H]%f.alto);
                int v=pos+b%r;
                U* p=f.sitio(v);
                bool a=finaliza(H,w,z,1),c=finaliza(H,w,z,2);
                assert(finaliza(H,w,z,0)==(a||c));
                if(b>=r)assert(p[0]==a&&p[1]==c);
                p[0]=a;p[1]=c;
                f.ambas[v]=a&&c;
            }
        }
    }
}

template<int l> inline void unir(U* t,const U* a,const U* b,int doble) {
    S128 c=-doble;
    for(int i=0;i<l;++i){
        c+=S128(a[i])+b[i];
        t[i]=U(c);
        c>>=64;
    }
    assert(c==0);
}

template<int l,bool libre>
void calcular(int j,int w,const Fila& f,const Fila& s,U* nueva,uint8_t* ambas) {
    // La anchura de todos los hijos es la de j+1. Se añade una palabra
    // por contador sólo al atravesar la frontera de 64 bits.
    const int d=f.l;
    assert(s.l==d && (d==l||d+1==l));
    int S=fuerza(j,w),r0=coord(dos[j]%s.alto);
    int factor=mitad[j];
    const auto& luz=corte[f.k];
    U nada[6]={};
    #pragma omp for schedule(static)
    for(int i=0;i<f.n;++i){
        int base=centro(i);
        int r=s.n==2?r0:r0+2*base;
        int pasa=r/s.n;
        r%=s.n;
        int a=s.donde[r],op=s.donde[r+1]-a;
        bool fija=i%2==j%2;
        for(int u=f.donde[i],h=0;u<f.donde[i+1];++u,++h){
            int v=a+(op==1?0:(pasa+3*h)%op);
            const U *x=f.sitio(u),*y=s.sitio(v);
            int dx=f.ambas[u],dy=s.ambas[v];
            int regla=libre?0:luz[U(base+h*f.m)*factor%f.alto].regla(S);
            U *t=nueva+2*l*u;
            // Si se consume el signo, el veto de 0 sólo da entrada al
            // impar. El veto de 1 sólo al par. Copiar x antes de pisarlo.
            if(fija){
                U antiguas[6]={};
                U *par=d==l?t+l:antiguas;
                if(libre||(!(regla&1)&&S>P)){
                    if(d==l)unir<l>(par,x,x+l,dx);
                    else {
                        S128 c=-dx;
                        for(int e=0;e<d;++e){c+=S128(x[e])+x[e+d];par[e]=U(c);c>>=64;}
                        assert(!c);
                    }
                }else fill_n(par,d,U(0));
                if(d!=l)copy_n(par,d,t+l);
                if(libre||!regla){
                    if(d==l)unir<l>(t,y,y+l,dy);
                    else {
                        S128 c=-dy;
                        for(int e=0;e<d;++e){c+=S128(y[e])+y[e+d];t[e]=U(c);c>>=64;}
                        assert(!c);
                    }
                }else if(!(regla&3)&&regla!=12)copy_n(y+((regla>>2)-1)*d,d,t);
                else fill_n(t,d,U(0));
                ambas[u]=0;
            }else{
                bool par=libre||(!(regla&1)&&S>Q);
                bool uno=libre||!(regla&11);
                bool dos=libre||!(regla&7);
                bool alta=libre||S>P;
                if(d==l){
                    unir<l>(t,par?x:nada,uno?y:nada,0);
                    unir<l>(t+l,alta&&par?x+l:nada,alta&&dos?y+l:nada,0);
                }else{
                    for(int e=0;e<=1;++e){
                        S128 c=0;
                        for(int k=0;k<d;++k){
                            if(!e||alta){
                                if(par)c+=x[e*d+k];
                                if(e?dos:uno)c+=y[e*d+k];
                            }
                            t[e*l+k]=U(c);
                            c>>=64;
                        }
                        t[e*l+d]=U(c);
                    }
                }
                int c=alta?int(par)*dx+int(!regla)*dy:0;
                assert(c<=2);
                ambas[u]=uint8_t(c);
            }
        }
    }
}

template<int l> void retroceder(int j,int h) {
    if(j+2<=W)filas[j+2]=Fila{};
    int a=piso(j)+1,b=min(j,W);
    if(!filas[a].n)filas[a].reservar(a,j+1);
    Fila otra;
    if(b==W)otra=filas[b];
    vector<U> nueva;
    #pragma omp parallel num_threads(h)
    for(int w=a;w<=b;++w){
        auto& f=filas[w];
        auto& s=w==W?otra:filas[w+1];
        bool ampliar=(H-j)%64==0;
        if(ampliar){
            #pragma omp single
            nueva.assign(2*l*f.donde[f.n],0);
        }
        U* p=ampliar?nueva.data():f.valores.data();
        if(fuerza(j,w)>P+(f.k+1)*(P-Q))calcular<l,true>(j,w,f,s,p,f.ambas.data());
        else calcular<l,false>(j,w,f,s,p,f.ambas.data());
        if(ampliar){
            #pragma omp single
            {
                f.valores.swap(nueva);
                f.l=l;
            }
        }
    }
}

array<U,6> obtener(int j,int w,int z,int t){
    array<U,6> a{};
    const auto& f=filas[w];
    int q=int(U(dos[j])*z%f.alto);
    int i=coord(q%f.m);
    int r=f.donde[i]+(q/f.m)%(f.donde[i+1]-f.donde[i]);
    const U* p=f.sitio(r);
    if(t==0){
        S128 c=-f.ambas[r];
        for(int b=0;b<f.l;++b){
            c+=S128(p[b])+p[b+f.l];
            a[b]=U(c);
            c>>=64;
        }
        assert(!c);
    }else if(t<3)copy_n(p+(t-1)*f.l,f.l,a.data());
    return a;
}

string decimal(int j,int w,int z,int modo) {
    int a=modo/2;
    assert(!a||(a<=2)==(z%3==2));
    auto p=obtener(j,w,z,(modo&1)|(a?1+(a-1)%2:0));
    string t="0";
    for(int m=383;m>=0;--m){
        int b=(p[m/64]>>(m%64))&1;
        for(char& k:t){b+=2*(k-'0');k='0'+b%10;b/=10;}
        if(b)t+=char('0'+b);
    }
    reverse(t.begin(),t.end());
    return t;
}

void volcar(ofstream& f,int j,int a,int b){
    for(int w=a;w<=b;++w)for(int z=1;z<filas[w].m;++z)if(z%3)
        for(int t=0;t<3;++t){
            auto d=obtener(j,w,z,t);
            f.write(reinterpret_cast<const char*>(d.data()),48);
        }
    assert(f);
}
}

int main(int argc,char** argv) {
    assert(argc==6);
    int k=stoi(argv[1]),h=stoi(argv[2]);
    assert(14<=k&&k<=15&&1<=h&&h<=6);
    Consultas q;
    q.abrir(argv[3]);
    ofstream fr(argv[4],ios::binary),tb(argv[5],ios::binary);
    assert(fr&&tb);
    double inicio=omp_get_wtime();
    construir(k,13,h);
    inicializar(h);
    q.escribir(H,decimal);
    void (*paso[])(int,int)={retroceder<1>,retroceder<2>,retroceder<3>,
        retroceder<4>,retroceder<5>,retroceder<6>};
    for(int j=H-1;j>=68;--j){
        paso[(H-j)/64](j,h);
        q.escribir(j,decimal);
        if(j>=69&&j<=108)volcar(fr,j,69,69);
        if(j==68)volcar(tb,j,43,68);
        if(j%10==0 || (H-j)%64==0){
            size_t bytes=0;
            for(auto& f:filas)bytes+=f.bytes();
            cerr<<"Fecha "<<j<<" MB "<<bytes/1000000<<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
        }
    }
    fr.close();tb.close();
    assert(fr&&tb&&cout);
}
