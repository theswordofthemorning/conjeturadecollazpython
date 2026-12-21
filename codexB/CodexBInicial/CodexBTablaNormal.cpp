// Codex B. Misma superficie a fecha 34 desde la coordenada 2^j Z.
#define EXPORTAR_PUERTO
#include "unSigno.cpp"
int main(int argc,char** argv){
    assert(argc==4);
    int h=stoi(argv[1]);
    assert(h>=1&&h<=5);
    ifstream f(argv[2],ios::binary);
    ofstream g(argv[3],ios::binary);
    iniciar(10);
    for(int w=43;w<=68;w++){
        auto& a=filas[w];
        a.crear(w);
        assert(a.l==6 && a.m==59049);
        for(int z=1;z<a.m;z++)if(z%3){
            int u=N(dos[68])*z%a.m;
            f.read(reinterpret_cast<char*>(a.sitio(orden(u))),3*48);
        }
    }
    assert(f&&f.peek()==char_traits<char>::eof());
    for(int j=67;j>=34;j--)seguir(j,h);
    for(int w=22;w<=34;w++)for(int z=1;z<59049;z++)if(z%3)
        for(int b=0;b<3;b++){
            Total c;
            consultar(c,34,w,z,b,1);
            g.write(reinterpret_cast<char*>(c.a.data()),48);
        }
    g.close();assert(g);
}
