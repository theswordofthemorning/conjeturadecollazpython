// Codex B. Comparar los 19 pesos en todos los restos que son unidades.
#include "CodexBLecturas16.h"
#include <iostream>
#include <omp.h>
int main(int argc,char**argv){
    using namespace Lecturas16;
    assert(argc==4);
    int h=stoi(argv[1]);
    ifstream f(argv[2],ios::binary),g(argv[3],ios::binary);
    for(int w=31;w<=49;w++){
        Normal a;
        Fisica b;
        a.abrir(f,w);b.abrir(g,w);
        assert(a.l==12&&b.l<=a.l);
        long long casos=0,suma=0,ambos=0;
        #pragma omp parallel for schedule(static) num_threads(h) reduction(+:casos,suma,ambos)
        for(int i=0;i<N;i++){
            for(int d=0;d<9;d++){
                int z=i/2*3+i%2+1+d*M;
                int e,k;
                const u32* x=a.posicion(z,e);
                const u32* y=b.posicion(z,k);
                assert(e==k&&k>=0&&k<=2);
                casos++;suma+=e;ambos+=e>0;
                for(int s=0;s<2;s++){
                    assert(!memcmp(x+s*a.l,y+s*b.l,b.l*sizeof(u32)));
                    for(int t=b.l;t<a.l;t++)assert(x[s*a.l+t]==0);
                }
            }
        }
        cout<<w<<' '<<casos<<' '<<ambos<<' '<<suma<<'\n';
        assert(casos==9*N);
    }
    assert(f.peek()==char_traits<char>::eof()&&g.peek()==char_traits<char>::eof());
}
