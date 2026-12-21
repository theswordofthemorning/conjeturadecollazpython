// Sólo se pide el valor de futuro en los puntos donde se altera
// alguna prohibición. La continuación y el vecino son los de F4-311.
#include "motorRetorno.h"
#include <sstream>

namespace Horizonte {
using namespace CodexBRetorno;
using namespace std;
struct Pedido {N x;uint8_t a,b;bool resta;};
struct Libro {
    vector<Pedido> cambios[50];
    ofstream salida;
    void abrir(const string& ruta){
        ifstream f(ruta);
        int j,a,b;
        N x;
        while(f>>j>>x>>a>>b){
            int n=abs(j);
            assert(corte<n&&n<=49&&x%65536==65535&&x<(N(1)<<n));
            assert(0<=a&&a<b&&b<=3&&(a|b)==b);
            cambios[n].push_back({x,uint8_t(a),uint8_t(b),j<0});
        }
        assert(f.eof());
        salida.open(ruta+".saldo");assert(salida);
    }
    void contar(int n){
        int utiles=0;
        for(auto [x,a,b,resta]:cambios[n]){
            int w=16,z=m-1,v=2,f=1,signo=-1;
            Entero u=Entero(x/65536+1)*43046721-1;
            for(int j=16;j<n;j++){
                int t=u&1;
                assert(unsigned(z)==u%m);
                if(j>=corte&&signo<0&&z%3==1)signo=t;
                f=cambiar(j,w,z,t,f);
                assert(f>=0);
                v=vecino[v][t];
                w+=t;
                z=tabla.paso(z,t);
                u=t?(3*u+1)/2:u/2;
            }
            assert((f|a)==a);
            if(v==1)continue;
            auto diferencia=[&](int marca){
                return menos(neto(n,w,z,v,a|marca),neto(n,w,z,v,b|marca));
            };
            Triple delta;
            delta[0]=diferencia(0);
            if(signo<0)for(int i=1;i<=2;++i)delta[i]=diferencia(i);
            else delta[2-signo]=delta[0];
            const auto cero=Contador{}.digitos;
            if(delta[0].digitos==cero&&delta[1].digitos==cero&&delta[2].digitos==cero)continue;
            salida<<(resta?-n:n)<<' '<<x;
            for(const auto& q:delta)salida<<' '<<q.decimal();
            salida<<'\n';
            ++utiles;
        }
        cerr<<"Afectan "<<n<<' '<<utiles<<" de "<<cambios[n].size()<<'\n';
        assert(salida);
    }
};
}

int main(int argc,char**argv){
    using namespace Horizonte;
    assert(argc>=6);
    int h=stoi(argv[1]);
    assert(h>=1&&h<=6);
    corte=36;
    tabla.cargar(argv[2]);
    preparar(13);
    leerVecino(argv[4]);
    frontera.open(argv[3],ios::binary);
    assert(frontera);
    vector<Libro> libros(argc-5);
    for(int i=5;i<argc;++i)libros[i-5].abrir(argv[i]);
    generar();
    for(int j=ultimo;j>corte;--j){
        if(j>=68)cargarFila(j+1);
        capa(j,h);
        if(j<=49)for(auto& li:libros)li.contar(j);
    }
    for(auto& li:libros){li.salida.close();assert(li.salida);}
}
