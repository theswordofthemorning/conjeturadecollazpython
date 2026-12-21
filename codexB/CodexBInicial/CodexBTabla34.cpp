// Codex B. Entrega todas las consultas de la fecha 34 desde la fila física de 68.
#define EXPORTAR_PUERTO
#include "palabrasSigno.cpp"
int main(int argc,char** argv){
    using namespace PalabrasSigno;
    assert(argc==4);
    int h=stoi(argv[1]);
    assert(h>=1&&h<=5);
    ifstream f(argv[2],ios::binary);
    ofstream g(argv[3],ios::binary);
    preparar(10);
    for(int w=43;w<=68;w++){
        auto& a=valores[w];a.reservar(w);
        for(int i=0;i<a.n;i++)for(int b=0;b<3;b++){
            Contador c;
            f.read(reinterpret_cast<char*>(c.digitos.data()),48);
            copy_n(c.digitos.begin(),a.d,a.posicion(i,b));
            for(int t=a.d;t<12;t++)assert(c.digitos[t]==0);
        }
    }
    assert(f&&f.peek()==char_traits<char>::eof());
    for(int j=67;j>=34;j--)etapa(j,h);
    for(int w=22;w<=34;w++)for(int z=1;z<59049;z++)if(z%3)
        for(int b=0;b<3;b++){
            auto c=leer(w,z,b);
            g.write(reinterpret_cast<char*>(c.digitos.data()),48);
        }
    g.close();assert(g);
}
