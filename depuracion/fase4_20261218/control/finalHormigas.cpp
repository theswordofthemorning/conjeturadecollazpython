// Distancia hasta (0,0) en el recuadro indicado. La marca 255 sólo
// denota ausencia de certificado en ese recuadro y horizonte.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

int main(int argc,char** argv) {
    assert(argc==5);
    int m=stoi(argv[1]),K=stoi(argv[2]),H=stoi(argv[3]);
    assert(1<=m && m<=20 && 1<=K && K<=15 && 1<=H && H<254);
    int R=1<<m,M=2*R,N=M*(K+1);
    vector<int> tres(K+1,1);
    for (int i=1;i<=K;++i) tres[i]=tres[i-1]*3;
    vector<array<int,2>> siguiente(N);
    for (int k=0;k<=K;++k) for (int d=-R;d<R;++d) {
        for (int a=0;a<=1;++a) {
            int b=(a+d+R)%2,h=k+b-a;
            int v=h<0 ? 1-3*d : tres[b]*d+b-(h<=K ? tres[h]*a : 0);
            int z=v/2;
            siguiente[k*M+d+R][a]=h>K || z<-R || z>=R ? N : abs(h)*M+z+R;
        }
    }
    vector<uint8_t> valor(N+1,255);
    valor[R]=0;
    for (int h=1;h<=H;++h) {
        for (int i=0;i<N;++i) if (valor[i]==255) {
            auto [x,y]=siguiente[i];
            if (valor[x]==h-1 || valor[y]==h-1) valor[i]=h;
        }
    }
    ofstream salida(argv[4],ios::binary);
    salida.write(reinterpret_cast<const char*>(valor.data()),N);
    assert(salida);
    cout<<"Cierre con |d| limitado, bits "<<m<<", niveles 0 a "<<K<<", horizonte "<<H<<'\n';
}
