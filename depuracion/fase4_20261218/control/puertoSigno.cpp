// Continúa las cuentas de F4-241 hasta la fecha 68.
// Orden del archivo: peso 43..68, unidad física z creciente,
// marca 0..2, doce cifras de 32 bits de menor a mayor (little endian).
// Se conserva el formato común para repetir consultas tempranas.
#define EXPORTAR_PUERTO
#ifdef PROGRAMA_B
#include "palabrasSigno.cpp"
#else
#include "unSigno.cpp"
#endif

int main(int argc,char** argv) {
    assert(argc==4);
    int h=std::stoi(argv[1]);
    assert(h>=1 && h<=12);
    std::ifstream peticion(argv[2]);
    std::ofstream salida(argv[3],std::ios::binary);
    assert(peticion && salida);
    int j,w,z,f,t=389;
    std::uint32_t uno=1;
    assert(*reinterpret_cast<unsigned char*>(&uno)==1);
#ifdef PROGRAMA_B
    using namespace PalabrasSigno;
    preparar(13);
    arrancar(h);
#else
    iniciar(13);
    inicio(h);
#endif
    while(peticion>>j>>w>>z>>f) {
        assert(68<j&&j<=t&&4961*j<7863*w&&w<=std::min(258,j));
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
#ifdef PROGRAMA_B
    while(t>68)etapa(--t,h);
#else
    while(t>68)seguir(--t,h);
#endif
    for(int i=43;i<=68;++i)for(int r=1;r<59049;++r)if(r%3) {
        for(int b=0;b<3;++b) {
#ifdef PROGRAMA_B
            auto a=leer(i,r,b);
            salida.write(reinterpret_cast<char*>(a.digitos.data()),48);
#else
            Total a;
            consultar(a,68,i,r,b,1);
            salida.write(reinterpret_cast<char*>(a.a.data()),48);
#endif
        }
    }
    salida.close();
    assert(salida);
}
