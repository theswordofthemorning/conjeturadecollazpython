// Codex B. Cruce por subfamilias de 33 bits. La suma vuelve a las columnas de 20.
// Directo: sumar las cotas por hoja (reproduce además toda la cuenta a 15).
// CONTRASTE: descontar sólo las diferencias en ramas de vecino aún activo.
#include "motorRetorno.h"
#include <gmpxx.h>
#include <memory>
#include <sstream>
namespace Escalon49 {
using namespace CodexBRetorno;
constexpr int J=36,F=49,D=F-J,C=1<<(J-16);
constexpr int A=14348907,B=1594323;
constexpr N MOD=N(A)<<D;

struct Datos {
    int alto=0;
    vector<int>indice;
    unique_ptr<U[]>base,extra;
    void abrir(ifstream& f,int w){
        int cab[4];
        f.read(reinterpret_cast<char*>(cab),sizeof(cab));
        const int count=2*B/3;
        assert(f&&cab[0]==w&&cab[1]==count&&cab[2]==(389-w)/32+1);
        alto=cab[2];
        assert(cab[3]>=0&&cab[3]<=2*count);
        size_t n=size_t(3)*alto*count;
        size_t k=size_t(3)*alto*cab[3];
        indice.resize(count);
        base.reset(new U[n]);extra.reset(new U[k]);
        f.read(reinterpret_cast<char*>(indice.data()),sizeof(int)*count);
        f.read(reinterpret_cast<char*>(base.get()),sizeof(U)*n);
        f.read(reinterpret_cast<char*>(extra.get()),sizeof(U)*k);
        assert(f);
        for(int i:indice)assert(i==-1||(i>=0&&(i>>1)+((i&1)?8:2)<=cab[3]));
    }
    const U* posicion(int z) const {
        int i=iresto(z%B),k=indice[i];
        int t=k<0?0:(z/B)%(k&1?9:3);
        return t?extra.get()+3*alto*((k>>1)+t-1):base.get()+3*alto*i;
    }
};
Datos altas[F+1];
vector<unsigned short> ganancias[17];
N pasoAlto[F+1];
struct Entrada {N x;Triple alta;};
vector<Entrada> pesadas;
vector<vector<unsigned>> retiros49(C);
vector<Triple> resultado;
const Contador cero{};

Contador leerDecimal(const string& v){
    mpz_class a(v);
    Contador t;
    size_t n=0;
    assert(a>=0&&mpz_sizeinbase(a.get_mpz_t(),2)<=384);
    mpz_export(t.digitos.data(),&n,-1,4,0,0,a.get_mpz_t());
    assert(n<=12);
    return t;
}
inline Contador minimo(const Contador& a,const Contador& b){
    for(int i=11;i>=0;--i)if(a.digitos[i]!=b.digitos[i])
        return a.digitos[i]<b.digitos[i]?a:b;
    return a;
}

inline Contador alta(const U* t,int l,int f){
    Contador r;
    if(f!=3)copy_n(t+l*f,l,r.digitos.begin());
    return r;
}
inline int siguiente(int j,int w,int z,int i,int f){
#ifdef CONTRASTE
    if(w<=j*4961/7863)return -1;
    // La cuenta ordinaria sólo emplea hasta 11 a estas fechas.
    // Las tablas completas se consultan directamente.
    int y=(z-1+(z%2?0:A))/2;
    Limites t(j,w,z%59049);
    t.directo=palabras[15][z].cota(j);
    t.uno=palabras[16][3*z+1].cota(j)-1;
    t.bajo=palabras[15][y].cota(j+1);
    t.alto=palabras[16][3*z+2].cota(j)-1;
    return condensar(proximo(z%59049,w,i),t.paso(j,w,z,estado(z,f),i));
#else
    int s=w*7863-j*4961;
    if(s<=0||s<ganancias[15][z])return -1;
    if(s<=7863)f|=1;
    if(f==3)return -1;
    if(z%3==1){
        if(f&(1<<i))return -1;
        f=0;
    }
    if(i){
        if(s+7863<ganancias[16][3*z+1])return -1;
        if(s-4961<ganancias[15][(z-1+(z%2?0:A))/2])f|=1;
        if(s+7863<ganancias[16][3*z+2])f|=2;
    }else if(s<=4961)return -1;
    return f==3?-1:f;
#endif
}

struct Subarbol {
    array<unsigned char,1<<D> vetos{};
    Triple total{},suma{};
    N hojas=0,vecinos=0,unidos=0;

    void recibir(int w,int z,int v,int f,int signo){
        hojas++;
        const auto& a=altas[w];
        const U* t=a.posicion(z);
        Triple h{},c{};
        h[0]=alta(t,a.alto,f);
        int r=z%59049;
        if(signo<0){
            h[1]=alta(t,a.alto,f|1);
            h[2]=alta(t,a.alto,f|2);
        }else h[2-signo]=h[0];
        if(!v)c=h;
        else if(v>1){
            vecinos++;
            auto interseccion=[&](int i){
                int g=f|i;
                return g==3?cero:minimo(h[i],neto(F,w,r,v,g));
            };
            c[0]=interseccion(0);
            if(signo<0){
                c[1]=interseccion(1);
                c[2]=interseccion(2);
                Contador d=c[1];
                d.sumar(c[2],12);
                c[0]=minimo(c[0],d);
            }else c[2-signo]=c[0];
        }else unidos++;
        for(int i=0;i<3;i++){
#ifdef CONTRASTE
            total[i].sumar(menos(h[i],c[i]),12);
#else
            suma[i].sumar(h[i],12);
            total[i].sumar(c[i],12);
#endif
        }
    }
    void seguir(int j,int w,N z,int v,int f,int s,unsigned mascara){
        if(j==F){
            if(!vetos[mascara])recibir(w,z%A,v,f,s);
            return;
        }
        int resto=z%A;
        for(int a=0;a<2;a++){
#ifdef CONTRASTE
            int i=a;
            int bit=i^(z&1);
#else
            int bit=a;
            int i=bit^(z&1);
#endif
            int proximoV=vecino[v][i];
#ifdef CONTRASTE
            if(!proximoV)continue;
#endif
            int r=siguiente(j,w,resto,i,f);
            if(r<0)continue;
            N t=bit?z+pasoAlto[w]:z;
            assert(t<(N(1)<<61));
            int signo=(s<0&&resto%3==1)?i:s;
            seguir(j+1,w+i,i?(3*t+1)/2:t/2,proximoV,r,signo,mascara|(bit<<(j-J)));
        }
    }
    Triple ejecutar(const Entrada& e){
        for(unsigned u:retiros49[e.x>>16]){
            int n=u&15;
            for(int k=u>>4;k<(1<<D);k+=(1<<n)){
                assert(!vetos[k]);
                vetos[k]=1;
            }
        }
        int w=16,v=2,f=1;
        N z=43046721*(1+(e.x>>16))-1;
        for(int i=16;i<J;++i){
            int b=z%2;
            v=vecino[v][b];
            f=siguiente(i,w,z%A,b,f);
            assert(f>=0&&v!=1);
            w+=b;
            z=b?(3*z+1)/2:z/2;
        }
        z%=MOD;
#ifdef CONTRASTE
        if(v)seguir(J,w,z,v,f,-1,0);
        for(int i=0;i<3;i++)total[i]=menos(e.alta[i],total[i]);
#else
        seguir(J,w,z,v,f,-1,0);
        for(int i=0;i<3;i++)assert(suma[i].digitos==e.alta[i].digitos);
#endif
        return total;
    }
};

void datosEntrada(const char* primera,const char* segunda,const char* vueltas){
    vector<int> sitio(C,-1);
    ifstream a(primera),b(segunda),c(vueltas);
    N x;
    string p,q,r;
    while(a>>x>>p>>q>>r){
        assert(x%65536==65535&&x<(N(1)<<J)&&sitio[x>>16]==-1);
        sitio[x>>16]=int(pesadas.size());
        pesadas.push_back({x,{}});
    }
    assert(a.eof()&&pesadas.size()==433970);
    int comunes=0;
    while(b>>x>>p>>q>>r){
        assert(x%65536==65535&&x<(N(1)<<J));
        int id=sitio[x>>16];
        if(id<0)continue;
        pesadas[id].alta={leerDecimal(p),leerDecimal(q),leerDecimal(r)};
        ++comunes;
    }
    assert(b.eof()&&comunes==433872);
    int n=0;
    while(c>>x){
        int j=34+(x>>5)%32;
        x>>=10;
        assert(j>=35&&j<=49&&x%65536==65535&&x<(N(1)<<j));
        n++;
        if(j<=J)continue;
        retiros49[(x>>16)%C].push_back(((x>>J)<<4)+(j-J));
    }
    assert(c.eof()&&n==5162173);
}

void cargarTablas(const char* archivo,const char* ruta){
    ifstream f(archivo,ios::binary);
    for(int w=piso(F);w<=F;w++)altas[w].abrir(f,w);
    assert(f.peek()==char_traits<char>::eof());
    if(string(ruta)!="-"){
        for(int k:{15,16}){
            ifstream g(string(ruta)+"/ganancia"+to_string(k),ios::binary);
            ganancias[k].resize(tres[k]);
            g.read(reinterpret_cast<char*>(ganancias[k].data()),2*tres[k]);
            assert(g&&g.peek()==char_traits<char>::eof());
        }
    }
#ifndef CONTRASTE
    assert(ganancias[16].size()==tres[16]);
#endif
    pasoAlto[0]=1;
    for(int w=1;w<=F;w++)pasoAlto[w]=pasoAlto[w-1]*3%MOD;
}
int calcular(int argc,char** argv){
    assert(argc==11||argc==12);
    int hilos=stoi(argv[1]);
    assert(1<=hilos&&hilos<=8);
    double inicio=omp_get_wtime();
    tabla.cargar(argv[2]);
    preparar(15);
    leerVecino(argv[3]);
    frontera.open(argv[4],ios::binary);
    assert(frontera);
    datosEntrada(argv[5],argv[6],argv[7]);
    generar();
    for(int j=ultimo;j>=F;--j){
        if(j>=68)cargarFila(j+1);
        capa(j,hilos);
    }
    // El índice de la fecha 49 y sus contadores bastan para las consultas.
    for(auto& a:capas)if(&a!=&capas[F])vector<int>().swap(a);
    cargarTablas(argv[8],argv[9]);
    const int limite=argc==12?stoi(argv[11]):int(pesadas.size());
    resultado.resize(limite);
    N suma=0,activos=0,fin=0;
    cerr<<"Preparada en "<<int(omp_get_wtime()-inicio)<<" segundos\n";
    #pragma omp parallel for num_threads(hilos) schedule(dynamic,64) reduction(+:suma,activos,fin)
    for(int i=0;i<limite;++i){
        if(pesadas[i].alta[0].digitos==cero.digitos)continue;
        Subarbol s;
        resultado[i]=s.ejecutar(pesadas[i]);
        suma+=s.hojas;
        activos+=s.vecinos;
        fin+=s.unidos;
        if(i%32768==0){
            #pragma omp critical
            cerr<<"Prefijo "<<i<<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
        }
    }
    cerr<<"Hojas "<<suma<<" vivos "<<activos<<" unidos "<<fin<<'\n';
    ofstream out(argv[10]);
    for(int i=0;i<limite;i++){
        out<<pesadas[i].x;
        for(auto& a:resultado[i])out<<' '<<a.decimal();
        out<<'\n';
    }
    out.close();assert(out);
    return 0;
}
}
int main(int argc,char**argv){return Escalon49::calcular(argc,argv);}
