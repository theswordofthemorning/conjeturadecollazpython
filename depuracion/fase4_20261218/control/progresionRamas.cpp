// Segundo recorrido. Propagar literalmente y+Cq junto al origen
// x+Pq. Si C ya es unidad, una inversión impar pide un trito.
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace ProgresionRamas {
using U=std::uint64_t;
using Lista=std::array<std::vector<int>,15>;
using Grupo=std::array<Lista,3>;
constexpr U base=589824;

struct Paso {
    std::array<U,36> pot{};
    Paso() {
        pot[0]=1;
        for(int k=1;k<36;++k)pot[k]=3*pot[k-1];
    }
    void invertir(U r,U y,U c,int t,int a,int n,Lista& l) const {
        U d=base*pot[a];
        assert(y>0 && y<c);
        if(c<d || (c==d && y<r+base*t)) {
            // Para las pendientes estrictas basta el control de
            // los orígenes bajos en el caso de un representante pequeño.
            assert(y<r+base*t || r+base*t<65536);
            l[a].push_back(t);
            return;
        }
        if(!n || (__uint128_t(c)<<n)>__uint128_t(d)*pot[n])return;
        if(c%3) {
            assert(a<14);
            int b=int(((2-y%3)*(c%3))%3);
            invertir(r,(2*(y+b*c)-1)/3,2*c,t+b*int(pot[a]),a+1,n-1,l);
        } else if(y%3==2) {
            invertir(r,(2*y-1)/3,2*(c/3),t,a,n-1,l);
        }
        invertir(r,2*y,2*c,t,a,n,l);
    }
    Grupo clases(U r) const {
        U y=r,c=9;
        int n=16;
        for(int j=0;j<16;++j) {
            if(y%2) {c*=3; ++n; y=3*y+1;}
            y/=2;
        }
        assert(y%3 && 27<=n && n<=32);
        Grupo f;
        invertir(r,(y-y%3)/3,c/3,0,0,n-1,f[0]);
        invertir(r,3*y+y%3,3*c,0,0,n+1,f[1]);
        invertir(r,y,c,0,0,n,f[2]);
        return f;
    }
};
}
