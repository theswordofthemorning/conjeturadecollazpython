// Primer cálculo de las firmas comunes para toda la progresión a+2^j q.
// -1 es una retirada binaria. Los otros términos son (e,h) con
// semilla 2^e x+h al gastar el peso efectivo del destino.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace SemillasCorte {
using N=std::uint64_t;
using U=__uint128_t;
using Par=std::pair<int,int>;
using Lista=std::vector<Par>;
using Firma=std::array<Lista,3>;
const Lista todas={{-1,0}};
struct Tabla {
    N t[41]{};
    Tabla() {
        t[0]=1;
        for(int i=1;i<=40;++i)t[i]=3*t[i-1];
    }
    void invertir(int j,N x,int v,int faltan,int l,N y,Lista& f) const {
        if(f==todas)return;
        assert(0<y && U(y)<(U(t[faltan])<<l));
        U paso=U(t[faltan])<<l;
        if(paso<(N(1)<<j) || (l==j && !faltan && y<x)) {
            assert(y<x);
            f=todas;
            return;
        }
        if(l+faltan>j+9)return;
        if(!faltan) {
            int e=l-j;
            assert(e>=0 && e<=9 && y%2==1);
            std::int64_t h=std::int64_t(y)-std::int64_t(x<<e);
            assert(3*std::abs(h)<=((v+3)<<e));
            for(int p=1;p<=16;++p) {
                int d=63-__builtin_clzll(t[p])-e;
                if(d>=0)assert((U(y)<<d)<=U(x)*t[p]);
            }
            f.emplace_back(e,int(h));
            return;
        }
        if(y%3==0)return;
        for(int i=(y%3==2?1:2);l+i+faltan-1<=j+9;i+=2) {
            U a=((U(y)<<i)-1)/3;
            assert(a==(N)a);
            invertir(j,x,v,faltan-1,l+i,N(a),f);
            if(f==todas)return;
        }
    }
    Firma calcular(int j,N x) const {
        N y=x;
        int w=0;
        for(int i=0;i<j;++i) {
            w+=y%2;
            y=(y%2?3*y+1:y)/2;
            assert(t[w]>(N(2)<<i));
        }
        assert(y%3&&y<t[w]&&w<=34);
        Firma f;
        for(int g=-1;g<=1;g++) {
            int l=g<0?0:g?1:2;
            N z=g<0?y/3:g?3*y+y%3:y;
            invertir(j,x,w+g,w+g,0,z,f[l]);
            std::sort(f[l].begin(),f[l].end());
            assert(std::adjacent_find(f[l].begin(),f[l].end())==f[l].end());
        }
        return f;
    }
};
}
