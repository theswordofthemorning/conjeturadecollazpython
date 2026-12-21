// Responder sólo en los estados solicitados, con las dos recurrencias
// de F4-218. Un registro contiene j, peso, resto y 2*modo+petición.
#define CIERRE_COMO_BIBLIOTECA
#ifdef POR_PALABRAS
#include "cotejarCierre.cpp"
#else
#include "cierreAltura.cpp"
#endif

int main(int argc,char** argv) {
#ifdef POR_PALABRAS
    assert(argc==4);
    Tabla tabla;
    tabla.cargar(argv[3]);
    vector<Nivel> filas(H+2);
#else
    assert(argc==4);
    tres[0]=1;
    for (int j=1;j<20;++j) tres[j]=3*tres[j-1];
    auto tabla=estados(K);
    vector<Fila> filas(H+2);
#endif
    int hilos=stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    ifstream archivo(argv[2]);
    int j,w,z,f;
    vector<array<int,4>> entradas;
    while (archivo>>j>>w>>z>>f) {
        assert(16<=j && j<=H && 4961*j/7863<w && w<=min(j,TOPE));
        assert(0<z && z<59049 && z%3 && 0<=f && f<10);
        entradas.push_back({j,w,z,f});
    }
    assert(archivo.eof() && !entradas.empty());
    sort(entradas.begin(),entradas.end(),greater<array<int,4>>());
#ifdef POR_PALABRAS
    frontera(tabla,filas,hilos);
#else
    preparar(filas,tabla,argv[3]);
#endif
    int fecha=H;
    for (auto [l,p,r,b]:entradas) {
        if (fecha>l) {
#ifdef POR_PALABRAS
            retroceso(tabla,filas,fecha-1,l,hilos);
#else
            retrocede(filas,tabla,fecha,TOPE,l,hilos,true);
#endif
            fecha=l;
        }
        cout<<l<<' '<<p<<' '<<r<<' '<<b<<' ';
#ifdef POR_PALABRAS
        cout<<filas[p][iresto(r)][b].decimal()<<'\n';
#else
        cout<<filas[p][indice(r)][b%2][b/2].texto()<<'\n';
#endif
    }
}
