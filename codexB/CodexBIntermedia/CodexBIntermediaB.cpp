// Codex B. Resto de T^j x, control de diez estados y palabras inversas.
// Cuentas a fecha 36 y almacenamiento opcional de la capa 49.
#include "inversion.hpp"
namespace Subfamilias {
using namespace Fisica;
using Triple=array<Contador,3>;
using Grande=__uint128_t;

void guardar49(const char *ruta){
    ofstream out(ruta,ios::binary);
    assert(out);
    for(int w=49*4961/7863+1;w<=49;++w){
        auto& a=filas[w];
        assert(a.altura==9&&a.h<=12);
        int metadatos[]={w,a.n,a.h,a.usados};
        out.write(reinterpret_cast<const char*>(metadatos),sizeof(metadatos));
        out.write(reinterpret_cast<const char*>(a.variantes.get()),sizeof(int)*a.n);
        out.write(reinterpret_cast<const char*>(a.normal.get()),sizeof(U)*3*a.h*a.n);
        out.write(reinterpret_cast<const char*>(a.mas.get()),sizeof(U)*3*a.h*a.usados);
    }
    out.close();
    assert(out);
}

Contador restar(Contador t,const Contador& y){
    N deuda=0;
    for(int i=0;i<12;i++){
        N d=deuda+y.digitos[i];
        deuda=t.digitos[i]<d;
        t.digitos[i]=U(t.digitos[i]-d);
    }
    assert(!deuda);
    return t;
}

Triple cargar(N x,int destino) {
    int w=16;
    Grande v=x;
    for(int i=0;i<16;i++){
        assert(v&1);
        v=(3*v+1)/2;
    }
    int z=v%modulo[16];
    int f=estado(z,1);
    int signo=-1;
    for(int j=16;j<destino;++j){
        int b=v%2;
        if(j>=36&&z%3==1&&signo<0)signo=b;
        f=Limites(j,w,z).paso(j,w,z,f,b);
        if(f<0)return {};
        w+=b;
        v=b?(3*v+1)/2:v/2;
        z=v%modulo[w];
    }
    f=condensar(z,f);
    if(f<0)return {};
    assert(w>destino*4961/7863 && z%3);
    auto& a=filas[w];
    U* s=a.leerZ(z);
    Triple salida{};
    for(int i=0;i<3;i++){
        int g=signo<0?f|i:(i==1+signo?3:f);
        if(g!=3)copy_n(s+a.h*g,a.h,salida[i].digitos.data());
    }
    return salida;
}

constexpr int M=1<<20;
vector<bool> suprimir(M);
vector<N> sacar[50];
void marcar(int j,N x){
    assert((x&65535)==65535&&x<(N(1)<<j));
    if(j>36){sacar[j].push_back(x);return;}
    for(N a=x;a<(N(1)<<36);a+=N(1)<<j){
        assert(!suprimir[a>>16]);
        suprimir[a>>16]=true;
    }
}

void cruzar(const char* p,const char* r){
    ifstream pares(p),retornos(r);
    N a,b;
    int i=0,k=0;
    while(pares>>a>>b)if(a%65536==65535){
        marcar(34,a);
        i++;
    }
    while(retornos>>a){
        int j=34+(a>>5)%32;
        assert(35<=j&&j<=49);
        marcar(j,a>>10);
        k++;
    }
    assert(pares.eof()&&retornos.eof()&&i==128567&&k==5162173);
}

void exportar(const vector<Triple>& quita) {
    int activos=0;
    Contador suma;
    for(int i=0;i<M;++i)if(!suprimir[i]){
        N x=(N(i)<<16)|65535;
        Triple v=cargar(x,36);
        for(int k=0;k<3;++k)v[k]=restar(v[k],quita[i][k]);
        if(v[0].digitos==Contador{}.digitos){
            assert(v[1].digitos==Contador{}.digitos&&v[2].digitos==Contador{}.digitos);
        }else{
            cout<<x;
            for(auto& a:v)cout<<' '<<a.decimal();
            cout<<'\n';
            activos++;
            suma.sumar(v[0],12);
        }
    }
    cerr<<"Prefijos "<<activos<<" total "<<suma.decimal()<<'\n';
}

int ejecutar(int argc,char** argv){
    assert(argc==4||argc==5);
    int hilos=stoi(argv[1]);
    assert(1<=hilos&&hilos<=8);
    double t=omp_get_wtime();
    cruzar(argv[2],argv[3]);
    preparar(15);
    for(int w=16;w<256;w++){cifras[w]=15;modulo[w]=tres[15];}
    inicializar(hilos);
    vector<Triple> quita;
    for(int j=388;j>=36;j--){
        if(j+2<=W)filas[j+2]=Banda{};
        for(int w=j*4961/7863+1;w<=min(j,W);w++)avanzar(j,w,hilos);
        if(j==49){
            if(argc==5)guardar49(argv[4]);
            quita.resize(M);
        }
        if(36<j&&j<=49)for(N x:sacar[j]){
            int i=(x>>16)%M;
            assert(!suprimir[i]);
            Triple a=cargar(x,j);
            for(int t=0;t<3;t++)quita[i][t].sumar(a[t],12);
        }
        if(j%20==0||j==36){
            int mayor=0,partidas=0;
            for(auto& a:filas){mayor=max(mayor,a.usados);partidas+=a.usados;}
            cerr<<"fecha "<<j<<" separadas "<<partidas<<" máximo "<<mayor<<" segundos "<<int(omp_get_wtime()-t)<<'\n';
        }
    }
    exportar(quita);
    return 0;
}
}
int main(int argc,char** argv){return Subfamilias::ejecutar(argc,argv);}
