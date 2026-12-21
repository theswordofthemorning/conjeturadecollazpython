// Guardar una fila por fecha, al llegar por primera vez al peso H.
// Orden de H=69 según la frontera publicada en las notas de Codex B.
// Se conserva como comprobación la consulta de F4-252 a fecha 68.
#define EXPORTAR_PUERTO
#include "unSigno.cpp"

int main(int argc,char**argv) {
    assert(argc==5);
    int hilos=stoi(argv[1]),H=stoi(argv[2]);
    assert(1<=hilos&&hilos<=8&&H>=69&&H<=71);
    ofstream frontera(argv[3],ios::binary),base(argv[4],ios::binary);
    uint32_t uno=1;
    assert(*reinterpret_cast<const unsigned char*>(&uno)==1);
    iniciar(13);
    inicio(hilos);
    auto guardar=[&](int j,int w,ostream& out) {
        int m=tres[nivel[w]];
        vector<array<N,6>> datos((m/3)*6);
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for(int i=0;i<2*m/3;++i) {
            int z=valor(i);
            for(int f=0;f<3;++f) {
                Total t;
                consultar(t,j,w,z,f,1);
                datos[i*3+f]=t.a;
            }
        }
        out.write(reinterpret_cast<const char*>(datos.data()),48*datos.size());
        assert(out);
    };
    for(int j=388;j>=68;--j) {
        seguir(j,hilos);
        if(j%20==0)cerr<<j<<" pasos\n";
        if(j>=H&&piso(j-1)<H-1)guardar(j,H,frontera);
    }
    for(int w=43;w<=68;++w)guardar(68,w,base);
    frontera.close();
    base.close();
    assert(frontera&&base);
}
