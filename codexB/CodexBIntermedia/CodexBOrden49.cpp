// Codex B. Orden canónico de la capa física antes de comparar la huella.
// Las reservas paralelas adquieren índices en distinto orden en cada corrida.
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

int main(int argc,char** argv){
    static_assert(sizeof(int)==4);
    assert(argc==2);
    ios::sync_with_stdio(false);
    ifstream f(argv[1],ios::binary);
    for(int w=31;w<=49;w++){
        array<int,4> datos{};
        f.read(reinterpret_cast<char*>(datos.data()),16);
        auto [peso,n,h,k]=datos;
        assert(f&&peso==w&&n==1062882&&h==(389-w)/32+1&&0<=k&&k<=2*n);
        vector<int> a(n);
        f.read(reinterpret_cast<char*>(a.data()),4*n);
        vector<int8_t> tipo(n);
        vector<bool> usados(k);
        int t=0;
        for(int i=0;i<n;i++){
            int x=a[i];
            if(x==-1)continue;
            int m=(x&1)?8:2;
            assert(x>=0&&x/2+m<=k);
            for(int j=0;j<m;j++){
                assert(!usados[x/2+j]);
                usados[x/2+j]=true;
            }
            tipo[i]=m;
            t+=m;
        }
        assert(t==k);
        cout.write(reinterpret_cast<const char*>(datos.data()),16);
        cout.write(reinterpret_cast<const char*>(tipo.data()),n);
        vector<char> p(12*h*n),s(12*h*k);
        f.read(p.data(),p.size());
        f.read(s.data(),s.size());
        assert(f);
        cout.write(p.data(),p.size());
        for(int i=0;i<n;i++)if(tipo[i])
            cout.write(s.data()+12*h*(a[i]/2),12*h*tipo[i]);
        assert(cout);
    }
    assert(f.peek()==char_traits<char>::eof());
}
