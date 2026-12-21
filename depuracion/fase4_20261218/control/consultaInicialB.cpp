// Cálculo con palabras inversas y restos físicos. Cada solicitud
// se expande por separado, incluida la prohibición que trae al llegar.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"

namespace Temprano {
using namespace PalabrasSigno;
struct Pedido {int j,w,z,f; Contador cuenta;};
int fin;
void recorrer(int j,int w,int z,int f,Contador& suma){
    if(f<0)return;
    if(j==fin){
        suma.sumar(leer(w,z%59049,f),12);
        return;
    }
    auto g=Limites(j,w,z);
    for(int b=0;b<=1;++b){
        int t=g.paso(j,w,z,estado(z,f),b);
        if(t<0)continue;
        int y=proximo(z,w,b);
        recorrer(j+1,w+b,y,condensar(y,t),suma);
    }
}

void calcular(int k,int h,const char* pedidos,const char* tabla){
    preparar(k);
    ifstream f(pedidos),e(tabla,ios::binary);
    for(int w=43;w<=68;++w){
        auto& a=valores[w];
        a.reservar(w);
        assert(a.n==39366&&a.d<=12);
        for(int i=0;i<a.n;++i)for(int b=0;b<3;++b){
            Contador c;
            e.read(reinterpret_cast<char*>(c.digitos.data()),48);
            copy_n(c.digitos.begin(),a.d,a.posicion(i,b));
            for(int j=a.d;j<12;j++)assert(!c.digitos[j]);
        }
    }
    assert(e&&e.peek()==char_traits<char>::eof());
    vector<Pedido> consultas;
    int actual=68;
    Pedido p;
    while(f>>p.j>>p.w>>p.z>>p.f){
        assert(p.j>=23&&p.j<=actual);
        if(p.j<fin){
            consultas.push_back(p);
            continue;
        }
        while(actual>p.j)etapa(--actual,h);
        Contador c=leer(p.w,p.z,condensar(p.z,p.f));
        cout<<p.j<<' '<<p.w<<' '<<p.z<<' '<<p.f<<' '<<c.decimal()<<'\n';
    }
    assert(f.eof());
    while(actual>fin)etapa(--actual,h);
    for(int w=15;w<=fin;++w){
        cifras[w]=min(w,k);
        modulo[w]=tres[cifras[w]];
    }
    #pragma omp parallel for num_threads(h) schedule(dynamic,192)
    for(unsigned i=0;i<consultas.size();++i){
        auto& a=consultas[i];
        assert(15<=a.w&&a.w<=a.j&&a.z%3&&a.z<modulo[a.w]);
        recorrer(a.j,a.w,a.z,condensar(a.z,a.f),a.cuenta);
    }
    for(const auto& a:consultas)
        cout<<a.j<<' '<<a.w<<' '<<a.z<<' '<<a.f<<' '<<a.cuenta.decimal()<<'\n';
}
}

int main(int argc,char**argv){
    using namespace Temprano;
    assert(argc==6);
    int h=stoi(argv[1]),k=stoi(argv[2]);fin=stoi(argv[3]);
    assert(1<=h&&h<=6&&10<=k&&k<=16&&23<fin&&fin<=68);
    calcular(k,h,argv[4],argv[5]);
}
