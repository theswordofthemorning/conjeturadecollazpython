#pragma once
// Codex B · Posiciones relativas de tres o cuatro impares.
// Rellena el coste en cada clase de la vuelta ternaria.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>

using I = int64_t;
using namespace std;
I pot3(int h){I r=1;while(h--)r*=3;return r;}
I inverso(I a,I m) {
    I r0=m,r1=a%m,x0=0,x1=1;
    while(r1) {
        I q=r0/r1;
        I b=r0-r1*q; r0=r1;r1=b;
        b=x0-x1*q;x0=x1;x1=b;
    }
    assert(r0==1);
    return (x0%m+m)%m;
}
struct Vuelta {
    I C,H,J;
    struct Paso {I base, donde, multiplica;};
    vector<Paso> tabla;
    Vuelta(int e):C(pot3(e)),H(pot3((e+1)/2)),J(C/H),tabla(H){
        // Para F(x)=4x+1, F^H(x)=x+F^H(0)(3x+1).
        // Aquí H^2 es múltiplo de C, por lo que la segunda parte
        // de la vuelta es una progresión en cada residuo módulo H.
        I x=0;
        for(I j=0;j<H;j++){
            tabla[x%H]={x,j,0};
            x=(4*x+1)%C;
        }
        assert(x%H==0 && H%J==0);
        for(I r=0;r<H;r++){
            auto &a=tabla[r];assert(a.base%H==r);
            a.multiplica=inverso((x/H)*(3*r+1),J);
        }
    }
    // Posición opuesta en la vuelta x ↦ 4x+1, que pasa por 0.
    inline I inicio(I x) const {
        auto a=tabla[x%H];
        I j=(((x-a.base+C)/H)*a.multiplica)%J;
        I d=a.donde+H*j;
        return d?C-d:0;
    }
};
// Guardamos sólo el coste mínimo por posición inicial. Entre
// sucesivas posiciones el coste aumenta dos unidades. Al intentar
// cruzar una vuelta basta su última franja de ancho B/2.
const I tramo=65536;
struct Barrido {
    Vuelta v;
    I C,B;
    vector<vector<uint32_t>> grupos;
    vector<I> medios;
    I cuenta=0;
    Barrido(int q,int r,I c,bool informe=true):v(q+r-1),C(v.C),B(c),grupos((C+tramo-1)/tramo),medios(B){
        assert(B>r && B<tramo && r>=2 && r<=4);
        medios[0]=1;
        for(I i=1;i<B;i++){
            I y=medios[i-1]; medios[i]=(y%2?y+C:y)/2;
        }
        I n=B-1;
        for(int i=2;i<r;i++)n=n*(B-i)/i;
        for(auto &g:grupos)g.reserve(n/grupos.size()+550);
        for(I a=1;a<B;a++){
            I x=medios[a];
            if(r==2){guarda(x,a);continue;}
            for(I b=a+1;b<B;b++){
                I y=(x+3*medios[b])%C;
                if(r==3){guarda(y,b);continue;}
                for(I d=b+1;d<B;d++)guarda((y+9*medios[d])%C,d);
            }
        }
        assert(n==cuenta);
        if(informe)cout<<q<<' '<<r<<' '<<B<<' '<<C<<' '<<n<<" /";
    }
    void guarda(I x,I d){
        I s=v.inicio(x); auto &g=grupos[s/tramo];
        g.push_back(((s%tramo)<<16)|(d+1));cuenta++;
    }
    template<class Recibe> void recorre(Recibe recibe) {
        array<uint16_t,tramo> puntos{};
        I c=2*C+1;
        for(int vuelta=0;vuelta<2;vuelta++){
            I desde=vuelta?0:max(I(0),(C-B)/tramo);
            for(I j=desde;j<I(grupos.size());j++){
                auto &g=grupos[j];
                puntos.fill(65535);
                for(auto a:g) {
                    auto &p=puntos[a>>16];
                    p=min(p,uint16_t(a));
                }
                I tope=min(tramo,C-j*tramo);
                for(I a=0;a<tope;a++) {
                    c=min(c+2,I(puntos[a]));
                    if(vuelta) recibe(j*tramo+a,c);
                }
            }
        }
    }
    void barre() {
        array<I,9> altos{},lugares{};
        recorre([&](I s,I c){
            auto &rr=altos[s%9];
            if(c>rr){rr=c;lugares[s%9]=s;}
        });
        for(auto u:altos)cout<<' '<<u;
        cout<<" /";
        for(auto u:lugares)cout<<' '<<u;
        cout<<endl;
    }
};
