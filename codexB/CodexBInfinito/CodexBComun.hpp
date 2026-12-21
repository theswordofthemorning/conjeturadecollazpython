#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <gmpxx.h>

namespace codexb {
using namespace std;
using I=__int128_t;
using N=mpz_class;
constexpr int S=1024;
constexpr int J=389,W=248;
inline I tres[54];
inline int piso[45];

inline void preparar(){
    tres[0]=1;
    for(int i=1;i<54;i++)tres[i]=3*tres[i-1];
    for(int i=1;i<=42;i++)while(tres[piso[i]]<(I(1)<<i))piso[i]++;
}

inline int suelo(I a,I b){
    assert(b>0 && a < (I(1)<<30)*b && -a < (I(1)<<30)*b);
    return a>=0?int(a/b):-int((-a+b-1)/b);
}

inline int techo(I a,I b){return -suelo(-a,b);}

struct Tabla{
    int pesos, k, estados;
    vector<uint64_t> datos;
    Tabla(const char* nombre,int p,int tope,int c):
        pesos(p),k(tope*S),estados(c),datos(size_t(c)*p*(k+2)*6){
        ifstream f(nombre,ios::binary);
        f.read(reinterpret_cast<char*>(datos.data()),datos.size()*sizeof(uint64_t));
        assert(f && f.peek()==EOF);
    }
    N cdf(int w,int c,int indice)const{
        assert(0<=w&&w<pesos&&0<=c&&c<estados);
        if(indice<0)return 0;
        N v;
        const size_t base=(size_t(c)*pesos+w)*(k+2);
        mpz_import(v.get_mpz_t(),6,-1,sizeof(uint64_t),0,0,
                   datos.data()+6*(base+min(indice,k+1)));
        return v;
    }
    N franja(int w,int c,int lo,int hi)const{
        if(hi<0||hi<lo)return 0;
        N n=cdf(w,c,hi)-cdf(w,c,min(k,lo-1));
        assert(n>=0);
        return n;
    }
};
} // namespace codexb
