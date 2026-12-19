// Segunda marcha, con la inversión paso a paso de visitas_tres.cpp.
// inversion.hpp contiene la parte de ese archivo anterior a su main.
// Allí el índice es floor(n/9) mod 3^14. Aquí se transforma a t.
#include "inversion.hpp"
#include <array>
#include <fstream>
#include <string>

int main(int argc,char **argv) {
    if (argc!=4) return 1;
    int q=std::stoi(argv[3]);
    std::ifstream datos(argv[1]), tabla(argv[2]);
    pot[0]=1;
    for (int j=1;j<25;++j) pot[j]=pot[j-1]*3;
    assert(q>=2 && q<=14);
    K=16;
    fin=41;
    const int d=pot[q];
    N r,x;
    int libres,a,b,c,k=0;
    while (datos>>r>>libres>>a>>b>>c) {
        x=r;
        int w=0;
        for (int j=0;j<16;++j) {
            w+=x%2;
            x=x%2 ? (3*x+1)/2 : x/2;
        }
        Fila &anterior=base[r%9];
        if (anterior.empty()) {
            anterior.resize(pot[14]);
            invertir(r,r,16,2,1,anterior);
            invertir(r,3*r+2,16,3,1,anterior);
        }
        marcas=anterior;
        invertir(r,x,0,w+2,2,marcas);
        invertir(r,x/3,0,w+1,4,marcas);
        invertir(r,3*x+x%3,0,w+3,8,marcas);
        std::vector<std::array<int,4>> bolsas(d);
        for (int i=0;i<int(pot[14]);i+=d)
            for (int j=0;j<d;++j) {
                auto u=marcas[i+j];
                if (!(u&3)) ++bolsas[j][u/4];
            }
        N v,m;
        tabla>>v>>m;
        assert(v==r && m==N(libres));
        int cubiertas=0;
        for (int t=0;t<d;++t) {
            auto fila=bolsas[(r/9+(N(t)<<16))%d];
            for (int j=0;j<3;++j) {
                int leido;
                tabla>>leido;
                assert(tabla && leido==fila[j]);
            }
            cubiertas+=fila[3];
        }
        assert(cubiertas==c);
        if (++k%500==0) std::cerr<<k<<std::endl;
    }
    N resto;
    assert(datos.eof() && !(tabla>>resto) && tabla.eof() && k==6800);
    std::cout<<"Coinciden "<<k<<" padres, con "<<d<<" columnas por cada uno de los tres estados.\n";
}
