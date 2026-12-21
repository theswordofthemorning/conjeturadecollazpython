// Codex B. Continuaciones de F4-241 al pagar el impar 69.
// Las coordenadas de salida son fecha decreciente y resto físico creciente.
#define EXPORTAR_PUERTO
#ifdef SEGUNDA
#include "palabrasSigno.cpp"
#else
#include "unSigno.cpp"
#endif
#include <fstream>

int main(int argc,char** argv) {
    assert(argc==4);
    const int hilos=std::stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    std::ofstream salida(argv[2],std::ios::binary),base(argv[3],std::ios::binary);
    unsigned uno=1;
    assert(*reinterpret_cast<const unsigned char*>(&uno)==1 && salida && base);
#ifdef SEGUNDA
    using namespace PalabrasSigno;
    preparar(13);
    arrancar(hilos);
#else
    iniciar(13);
    inicio(hilos);
#endif
    for (int j=388;j>=68;--j) {
#ifdef SEGUNDA
        etapa(j,hilos);
#else
        seguir(j,hilos);
#endif
        if(j>108) continue;
        const int primero = j>68 ? 69 : 43;
        const int ultimo = j>68 ? 69 : 68;
        const int m = j>68 ? 177147 : 59049;
        auto& f = j>68 ? salida : base;
        for (int w=primero;w<=ultimo;++w)
            for(int z=1;z<m;++z) if(z%3)
                for(int g=0;g<3;++g) {
#ifdef SEGUNDA
                    auto cuenta=leer(w,z,g);
                    f.write(reinterpret_cast<const char*>(cuenta.digitos.data()),48);
#else
                    Total cuenta;
                    consultar(cuenta,j,w,z,g,1);
                    f.write(reinterpret_cast<const char*>(cuenta.a.data()),48);
#endif
                }
        assert(f);
    }
    salida.close();
    base.close();
    assert(salida && base);
}
