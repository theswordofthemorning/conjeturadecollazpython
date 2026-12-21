// Cotejo por resto de destino. Los pesos se recorren en orden
// decreciente dentro de cada resto. Las cotas van en vectores separados.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using N=std::uint64_t;
using I=std::size_t;

int main(int argc,char** argv) {
    assert(argc==2);
    int hilos=std::stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    int k,L,E;
    N escala;
    std::cin>>k>>L>>escala>>E;
    assert(std::cin && k>=3 && k<=10 && E>=2 && L>=E && L<=1024);
    assert(escala>0 && escala<=10000000000000ULL);
    I ancho=1;
    for (int i=0;i<k;++i) ancho*=3;
    std::vector<N> inferior,superior,inf,sup;
    I columnas=0;
    for (int fecha=L;fecha>=0;--fecha) {
        int f,j;
        std::cin>>f>>j;
        assert(std::cin && fecha==f && j>0 && j<=fecha+1);
        I n=I(j+2);
        assert(fecha==L || (n<=columnas && n+1>=columnas));
        std::vector<N> a(n),b(n);
        for (I i=0;i<n;++i) {
            std::cin>>a[i]>>b[i];
            assert(std::cin && a[i]<=b[i] && b[i]<=escala*ancho);
        }
        inf.resize(ancho*n);
        sup.resize(ancho*n);
        #pragma omp parallel for num_threads(hilos) schedule(static)
        for (I z=0;z<ancho;++z) {
            I orig=z*n;
            I par=columnas*(2*z%ancho);
            I x=(z%3==2 ? (2*z-1)/3 : 0);
            I i1=columnas*x;
            I i2=columnas*((x+ancho/3)%ancho);
            I i3=columnas*((x+2*ancho/3)%ancho);
            inf[orig+n-1]=a.back();
            sup[orig+n-1]=b.back();
            for (I p=n-1;p-->0;) {
                N bajo=0,alto=0;
                if (fecha==L) {
                    alto=z%3 ? b[p] : 0;
                } else {
                    N l=inferior[par+p],u=superior[par+p];
                    if (z%3==2) {
                        I v=p+1;
                        N t=inferior[i1+v]+inferior[i2+v]+inferior[i3+v];
                        N s=superior[i1+v]+superior[i2+v]+superior[i3+v];
                        if (t*3>l) l=t*3;
                        u+=3*s;
                    }
                    bajo=l>>2;
                    alto=(u>>2)+int((u&3)!=0);
                    if (alto>b[p]) alto=b[p];
                }
                assert(bajo<=alto);
                inf[orig+p]=bajo;
                sup[orig+p]=alto;
            }
        }
        inferior.swap(inf);
        superior.swap(sup);
        columnas=n;
        if (fecha<E) for (int p=0;p<2;++p) {
            for (I z=0;z<ancho;++z) {
                I i=z*n+p;
                std::cout<<fecha<<' '<<p-1<<' '<<z<<' '<<inferior[i]<<' '<<superior[i]<<'\n';
            }
        }
    }
    assert(std::cout);
}
