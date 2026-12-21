// Responder consultas anteriores o iguales a 68 reutilizando las filas
// físicas que entregaron los dos recorridos completos.
#define EXPORTAR_PUERTO
#ifdef PROGRAMA_B
#include "palabrasSigno.cpp"
#else
#include "unSigno.cpp"
#endif

int main(int argc,char** argv) {
    assert(argc==4 || argc==5);
    int h=std::stoi(argv[1]);
    assert(h>=1 && h<=12);
    std::ifstream peticion(argv[2]);
    std::ifstream entrada(argv[3],std::ios::binary);
    assert(peticion && entrada);
    int j,w,z,f,t=68;
    std::uint32_t uno=1;
    assert(*reinterpret_cast<unsigned char*>(&uno)==1);
#ifdef PROGRAMA_B
    using namespace PalabrasSigno;
    preparar(10);
    for(int i=43;i<=68;++i) {
        auto& a=valores[i];
        a.reservar(i);
        assert(a.n==39366&&a.d<=12);
        for(int k=0;k<a.n;++k)for(int b=0;b<3;++b) {
            Contador v;
            entrada.read(reinterpret_cast<char*>(v.digitos.data()),48);
            std::copy_n(v.digitos.data(),a.d,a.posicion(k,b));
            for(int l=a.d;l<12;++l)assert(!v.digitos[l]);
        }
    }
#else
    iniciar(10);
    for(int i=43;i<=68;++i) {
        auto& a=filas[i];
        a.crear(i);
        assert(a.n==39366&&a.l==6);
        for(int r=1;r<59049;++r)if(r%3) {
            int u=N(dos[68])*r%a.m;
            entrada.read(reinterpret_cast<char*>(a.sitio(orden(u))),3*48);
        }
    }
#endif
    assert(entrada && entrada.peek()==std::char_traits<char>::eof());
    while(peticion>>j>>w>>z>>f) {
        assert(16<=j&&j<=t&&4961*j<7863*w&&w<=j);
        if(j<68&&t==68&&argc==5)larga(argv[4]);
#ifdef PROGRAMA_B
        while(t>j)etapa(--t,h);
        auto c=leer(w,z,condensar(z,f));
#else
        while(t>j)seguir(--t,h);
        Total c;
        consultar(c,j,w,z,bandera(z,f),1);
#endif
        std::cout<<j<<' '<<w<<' '<<z<<' '<<f<<' '<<c.decimal()<<'\n';
    }
    assert(peticion.eof());
}
