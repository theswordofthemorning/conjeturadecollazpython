// Cálculo independiente de las semillas mediante la banda de valores
// de cada pendiente posible. Se avanza en bloques de once pasos.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace BandasCorte {
using N=std::uint64_t;
using U=__uint128_t;
using Lista=std::vector<std::pair<int,int>>;
using Firma=std::array<Lista,3>;
struct Salto {N y;int w;};
struct Tabla {
    N tres[41]{};
    std::array<Salto,4096> restos{};
    Tabla() {
        tres[0]=1;
        for(int i=1;i<=40;++i)tres[i]=3*tres[i-1];
        for(int k=0;k<=11;++k)for(int i=0;i<1<<k;++i) {
            N z=i;
            int w=0;
            for(int n=0;n<k;++n) {
                w+=z&1;
                z=(z&1 ? 3*z+1 : z)/2;
            }
            restos[(1<<k)+i]={z,w};
        }
    }
    template<class A>
    bool llega(A y,int l,N z,int w) const {
        while(l>11) {
            auto r=restos[2048+(y&2047)];
            w-=r.w;
            l-=11;
            if(w<0||w>l)return false;
            y=(y>>11)*tres[r.w]+r.y;
        }
        auto r=restos[(1<<l)+(y&((1<<l)-1))];
        return w==r.w && (y>>l)*tres[w]+r.y==z;
    }
    Lista buscar(int j,N x,N z,int v) const {
        if(z<x&&tres[v]<=(N(1)<<j))return {{-1,0}};
        for(int p=1;p<=v;++p) {
            int l=j-(63-__builtin_clzll(tres[v-p]))-int(v!=p);
            if(l<p || (U(3)*tres[v-p]<<l)<(N(2)<<j))continue;
            assert((U(tres[v-p])<<l)<=(N(1)<<j));
            N r=(U(z)<<l)/tres[p];
            for(N y=(r>unsigned(p)?r-p/3:1)|N(1);y<x&&y<=r;y+=2)
                if(llega(U(y),l,z,p))return {{-1,0}};
        }
        Lista f;
        for(int e=0;e<=9;++e) {
            int l=j+e;
            U numerador=U(z)<<l;
            N base=numerador/tres[v];
            N ancho=(N(v)<<e)/3;
            assert(base>ancho+1);
            // La cota con los dos pisos puede incluir un entero extra.
            for(N y=(base-ancho)|N(1);y<=base;y+=2) {
                bool valido=l<=40 ? llega(y,l,z,v):llega(U(y),l,z,v);
                if(valido)f.emplace_back(e,int(std::int64_t(y)-std::int64_t(x<<e)));
            }
        }
        return f;
    }
    Firma calcular(int j,N x) const {
        N y=x;
        int w=0;
        for(int i=0;i<j;++i) {
            auto r=restos[2+(y&1)];
            w+=r.w;
            y=(y/2)*tres[r.w]+r.y;
        }
        return {buscar(j,x,y/3,w-1),buscar(j,x,3*y+y%3,w+1),buscar(j,x,y,w)};
    }
};
}
