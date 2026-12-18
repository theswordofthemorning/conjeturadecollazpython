// Contraste de los sufijos por inversiones directas. Se eleva el argumento
// físico un dígito cada vez en vez de sumar inversos en un módulo común.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using N=uint64_t;

struct Ensayo {
    const vector<int>& f;
    int q,b,l;
    vector<set<N>> resueltos;
    vector<N> tres;
    N bruto=0;
    Ensayo(const vector<int>& tabla,int corte,int longitud,int alto)
        :f(tabla),q(corte),b(longitud),l(alto),resueltos(b+1),tres(b+1,1) {
        for (int j=1;j<=b;++j) tres[j]=3*tres[j-1];
    }
    void probar(int d,int j,N u,N x) {
        if (d+l>f[q]-(b-j)) return;
        if (d+l<=f[q-b+j]) {
            if (j==b) ++bruto;
            resueltos[j].insert(u);
            return;
        }
        if (j>=b) return;
        probar(d+1,j,u,2*x);
        for (N i=0;i<3;++i) {
            N z=x+(i<<d);
            if (z%3==2) {
                probar(d+1,j+1,u+i*tres[j],(2*z-1)/3);
                break;
            }
        }
    }
    void medir() {
        probar(0,0,0,0);
        N neto=0;
        for (N z:resueltos[b]) {
            int j=b-1;
            while (j>=0 && !resueltos[j].count(z%tres[j])) --j;
            if (j<0) ++neto;
        }
        cout<<b<<','<<q<<','<<l-f[q-b]<<','<<bruto<<','<<neto<<'\n';
    }
};
int main(int argc,char** argv) {
    if (argc!=4) return 2;
    const int b=stoi(argv[1]),primero=stoi(argv[2]),hasta=stoi(argv[3]);
    if (b<=0 || b>16 || primero<b+1 || primero>hasta || hasta>200) return 2;
    // floor((q+2)*log2(3)) por multiplicación de enteros de 16 bits.
    vector<int> f;
    vector<int> potencia{3};
    for (int q=0;q<=hasta;++q) {
        int acarreo=0;
        for (int& t:potencia) {
            int v=t*3+acarreo;
            t=v&65535;
            acarreo=v>>16;
        }
        if (acarreo) potencia.push_back(acarreo);
        f.push_back(16*int(potencia.size()-1)+31-__builtin_clz(unsigned(potencia.back())));
    }
    cout<<"cifras,corte,desnivel,brutos,netos\n";
    for (int q=primero;q<=hasta;++q)
        if (f[q]==f[q-1]+2)
            for (int l=f[q-b]+1;l<=f[q]-b;++l)
                Ensayo(f,q,b,l).medir();
}
