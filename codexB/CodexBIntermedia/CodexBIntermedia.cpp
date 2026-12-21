// Codex B. Precisión 15 desde el impar 16 hasta la saturación.
// Omitimos el autómata del vecino, conservando pares y retornos hasta 49.
#include "motor.hpp"
#include <gmpxx.h>
using Unidad=array<U,6>;
using Grupo=array<Unidad,3>;
constexpr int nodos=1<<18;
vector<U> antichain[50];

string numero(const Unidad& a){
    mpz_class z;
    mpz_import(z.get_mpz_t(),6,-1,8,0,0,a.data());
    return z.get_str();
}
void agrega(Unidad& x,const Unidad& y) {
    sumar(x.data(),x.data(),y.data(),6,6);
}
Unidad resta(const Unidad &a,const Unidad& b) {
    Unidad x{};
    U debe=0;
    for (int i=0;i<6;i++) {
        A r=A(b[i])+debe;
        debe=A(a[i])<r;
        x[i]=a[i]-U(r);
    }
    assert(!debe);
    return x;
}
void entradas(const char* pares,const char* vueltas){
    ifstream p(pares),v(vueltas);
    U x,y;
    while(p>>x>>y)if(x%65536==65535)antichain[34].push_back(x);
    int h=0;
    while(v>>x){
        int j=34+x/32%32;
        assert(35<=j&&j<=49);
        antichain[j].push_back(x/1024);h++;
    }
    assert(p.eof()&&v.eof()&&h==5162173&&antichain[34].size()==128567);
}

struct Acceso {
    int w,z,f,signo;
    bool calcular(int J,U x,int desde){
        A v=A(43046721)*(1+(x>>16))-1;
        w=16;f=1;signo=-1;
        for(int j=16;j<J;j++){
            int b=v%2;
            z=v%tres[K[w]];
            int s=fuerza(j,w);
            if(s<=0)return false;
            int m=corte[K[w]][z].regla(s);
            if((m&1)||(b&&(m&2)))return false;
            f|=(s<=P);
            if(f==3)return false;
            if(z%3==1){
                if(f&(1<<b))return false;
                f=0;
                if(j>=desde&&signo<0)signo=b;
            }
            if(b){
                f|=m>>2;
                if(f==3)return false;
                ++w;v=3*v+1;
            }
            v/=2;
        }
        z=v%tres[K[w]];
        return fuerza(J,w)>0;
    }
    Grupo leer(int J) const {
        auto &a=filas[w];
        assert(a.n&&z%3);
        int q=U(dos[J])*z%a.alto,i=coord(q%a.m);
        int p=a.donde[i]+(q/a.m)%(a.donde[i+1]-a.donde[i]);
        Grupo r{};
        for(int h=0;h<3;h++){
            if(signo<0 ? ((f|h)==3) : (h==1+signo))continue;
            int b=signo<0?(f|h):f;
            copy_n(a.celdas(p)+a.l*b,a.l,r[h].data());
        }
        return r;
    }
};
struct Saldo {
    int j;
    vector<Grupo> quitar;
    vector<bool> omitida;
    void iniciar(int J) {
        j=J;
        quitar.resize(1<<(j-16));
        omitida.resize(quitar.size());
        for(int i=34;i<=j;i++)for(U x:antichain[i]){
            assert(x%65536==65535&&x<(U(1)<<i));
            for(U k=x>>16;k<quitar.size();k+=U(1)<<(i-16)){
                assert(!omitida[k]);omitida[k]=true;
            }
        }
    }
    void descuento(int J){
        if(J<=j)return;
        for(U x:antichain[J]){
            Acceso c;
            if(!c.calcular(J,x,j))continue;
            auto t=c.leer(J);
            int i=(x>>16)%quitar.size();
            assert(!omitida[i]);
            for(int b=0;b<3;b++)agrega(quitar[i][b],t[b]);
        }
    }
    void finales(string ruta) {
        ofstream o(ruta+to_string(j));
        int n=0;
        Unidad total{};
        if(j==34)o<<"cabecera,libre,izquierda,derecha\n";
        char sep=j==34?',':' ';
        for(size_t i=0;i<quitar.size();i++){
            U x=i*65536+65535;
            Acceso c;
            Grupo a{};
            if(!omitida[i]&&c.calcular(j,x,j))a=c.leer(j);
            for(int b=0;b<3;b++)a[b]=resta(a[b],quitar[i][b]);
            if(a[0]==Unidad{}) {
                assert(a[1]==Unidad{}&&a[2]==Unidad{});
                if(j>34)continue;
            } else n++;
            o<<x;
            for(auto &v:a)o<<sep<<numero(v);
            o<<'\n';
            agrega(total,a[0]);
        }
        o.close();assert(o);
        cerr<<"corte "<<j<<" prefijos "<<n<<" total "<<numero(total)<<"\n";
    }
};
int main(int argc,char**argv){
    assert(argc==7);
    int k=stoi(argv[1]),h=stoi(argv[2]),maxJ=stoi(argv[3]);
    assert(1<=h&&h<=8&&34<=maxJ&&maxJ<=38&&maxJ%2==0&&k==15);
    entradas(argv[4],argv[5]);
    vector<Saldo> casos((maxJ-34)/2+1);
    for(size_t c=0;c<casos.size();c++)casos[c].iniciar(34+2*c);
    double inicio=omp_get_wtime();
    construir(k,13,h);
    inicial(h);
    for(int j=388;j>=34;j--){
        retrocede(j,h);
        if(j<=49)for(auto& c:casos){
            c.descuento(j);
            if(j==c.j)c.finales(argv[6]);
        }
        if(j%20==0||j==34)cerr<<"fecha "<<j<<" segundos "<<int(omp_get_wtime()-inicio)<<'\n';
    }
}
