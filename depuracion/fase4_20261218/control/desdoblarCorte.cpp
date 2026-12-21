// Frontera hasta peso 69 de Codex B. Se toma el motor en una copia
// temporal, con su tabla intacta y sin su main de fecha hasta 34.
// Las retiradas más cortas se separan de las que hay que descontar.
#include "motorRetorno.h"

namespace Desdoblar {
using namespace CodexBRetorno;
using namespace std;

void prepararRutas(const char* pares,const char* vueltas,vector<bool>& omitidos){
    ifstream p(pares),q(vueltas);
    N x,y;
    int antes=0,tarde=0;
    auto retirarNodo=[&](int j,N a){
        assert(j>=34&&j<=49&&a%65536==65535&&a<(N(1)<<j));
        if(j>corte)retiros[j].push_back(a);
        else for(N t=a>>16;t<omitidos.size();t+=N(1)<<(j-16)){
            assert(!omitidos[t]);
            omitidos[t]=true;
        }
    };
    while(p>>x>>y)if(x%65536==65535){
        retirarNodo(34,x);
        ++antes;
    }
    while(q>>x){
        retirarNodo(34+x/32%32,x/1024);
        ++tarde;
    }
    assert(p.eof()&&q.eof()&&antes==128567&&tarde==5162173);
}

void seguirHasta(int hilos,const vector<bool>& omitidos){
    int d=1<<(corte-16);
    generar();
    for(int j=ultimo;j>=corte;--j){
        if(j>=68)cargarFila(j+1);
        capa(j,hilos);
        if(j==50)retirar.resize(d);
        if(j<50&&j>corte)descontar(j);
    }
    int cuantos=0;
    Contador suma;
    const auto cero=Contador{}.digitos;
    for(int k=0;k<d;++k){
        if(omitidos[k])continue;
        N x=65536*N(k)+65535;
        auto c=ruta(x,corte);
        for(int i=0;i<3;++i)c[i]=menos(c[i],retirar[k][i]);
        if(c[0].digitos==cero){
            assert(c[1].digitos==cero&&c[2].digitos==cero);
            continue;
        }
        ++cuantos;
        suma.sumar(c[0],12);
        cout<<x;
        for(int i=0;i<3;++i)cout<<' '<<c[i].decimal();
        cout<<'\n';
    }
    cerr<<"Prefijos "<<cuantos<<" total "<<suma.decimal()<<'\n';
}
}

int main(int argc,char** argv){
    using namespace Desdoblar;
    assert(argc==8);
    int hilos=stoi(argv[1]);
    corte=stoi(argv[2]);
    assert(1<=hilos&&hilos<=8&&corte>=34&&corte<=38);
    tabla.cargar(argv[3]);
    preparar(13);
    leerVecino(argv[7]);
    frontera.open(argv[4],ios::binary);
    assert(frontera);
    vector<bool> omitidos(1<<(corte-16));
    prepararRutas(argv[5],argv[6],omitidos);
    seguirHasta(hilos,omitidos);
}
