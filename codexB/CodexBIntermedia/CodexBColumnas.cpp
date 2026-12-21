// Codex B. Reproducir sin agrupar por firma.
// Con ambos signos activos se resta el exceso sobre cualquiera de las dos cotas.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <gmpxx.h>
using namespace std;
using N=uint64_t;
using Z=mpz_class;
using T=array<Z,3>;
constexpr int M=1<<20;
constexpr int H=100590;
struct Entrada {
    T valor;
    bool activa=false;
};
vector<Entrada> segunda(M);
struct Fila {
    int firma;
    Z l,r,solape;
};
vector<Fila> lotes;
int posicion(N x){
    assert((x&65535)==65535&&x<(N(1)<<36));
    return int(x>>16);
}

void restaurar(const char* primera,const char* otra,const char* claves,const char* contraste){
    ifstream a(primera),b(otra),c(claves),d(contraste);
    Z u,l,r;
    N x;
    while(b>>x>>u>>l>>r){
        auto& s=segunda[posicion(x)];
        assert(!s.activa&&u>=l&&u>=r&&l+r>=u&&min(l,r)>=0);
        s.activa=true;
        s.valor={u,l,r};
    }
    assert(b.eof());
    while(a>>x>>u>>l>>r){
        N y;
        int k;
        c>>y>>k;
        assert(c&&x==y&&0<=k&&k<H);
        const auto& [v,p,q]=segunda[posicion(x)].valor;
        Z L=min(l,p),R=min(r,q);
        Z S=L+R;
        Z quitar=max(Z(0),max(Z(S-u),Z(S-v)));
        Z A,B,C;
        d>>y>>A>>B>>C;
        assert(d&&x==y&&B==L&&C==R&&A+quitar==S);
        lotes.push_back({k,L,R,quitar});
    }
    assert(a.eof()&&lotes.size()==433970);
    assert(!(c>>x)&&c.eof()&&!(d>>x)&&d.eof());
}
void sumar(const char* ruta){
    ifstream f(ruta);
    vector<array<unsigned,45>> pesos(H);
    cout<<"padre,nivel,despues\n";
    for(int p:{65535,262143,327679,458751,524287}){
        for(auto& fila:pesos)for(auto &v:fila)f>>v;
        assert(f);
        array<Z,15> total;
        for(auto& t:lotes){
            auto& v=pesos[t.firma];
            for(int i=0;i<15;i++){
                mpz_ptr a=total[i].get_mpz_t();
                mpz_addmul_ui(a,t.l.get_mpz_t(),v[3*i+1]);
                mpz_addmul_ui(a,t.r.get_mpz_t(),v[3*i]);
                mpz_submul_ui(a,t.solape.get_mpz_t(),v[3*i+2]);
            }
        }
        for(int i=0;i<15;i++)cout<<p<<','<<i<<','<<total[i]<<'\n';
    }
    int x;
    assert(!(f>>x)&&f.eof());
}

int main(int argc,char** argv){
    ios::sync_with_stdio(false);
    assert(argc==6);
    restaurar(argv[1],argv[2],argv[3],argv[4]);
    sumar(argv[5]);
}
