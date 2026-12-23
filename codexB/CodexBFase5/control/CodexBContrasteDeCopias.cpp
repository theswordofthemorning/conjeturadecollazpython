// Codex B · Segundo cálculo. Marca intervalos en una vuelta con un bit
// por clase. Verifica directamente la congruencia para cada intervalo.
// Comprueba también el testigo de imposibilidad a plazo una unidad menor.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <unordered_map>
using namespace std;
using u=uint64_t;
using amplia=__uint128_t;

u potencia(u a,int n) {u b=1; while(n--) b*=a; return b;}
u inv2(u y,u m) {return (y%2 ? y+m:y)/2;}
u producto(u a,u b,u m) {return amplia(a)*b%m;}

struct Prueba {
    u L,C,N,H,K,testigo;
    vector<u> baja,alta,resto,cuartas;
    vector<u> bits,pares,triples;
    vector<unsigned char> filtro;
    unordered_map<u,u> prohibidas;
    u cuenta=0;

    Prueba(int q,int r,u l,u s):L(l),C(potencia(3,q+r-1)),N(3*C),
        H(potencia(3,11)),K(C/H),testigo(s),baja(H),alta(K),resto(K),
        cuartas(H),bits((C+63)/64),pares(L),triples(L),filtro(1u<<20){
        assert(C%H==0 && K && r>=3 && r<=4 && s<C && l>=6);
        // Si Y=1+3x, busca i de forma que Y·4^i = 1 módulo 3H.
        u base=1,valor=1;
        for(u i=0;i<H;i++){
            baja[((valor-1)/3)%H]=i;
            cuartas[i]=base;
            valor=inv2(inv2(valor,N),N);
            base=base*4%N;
        }
        u y=1;
        for(u i=0;i<K;i++){
            assert((y-1)%(3*H)==0);
            alta[(y-1)/(3*H)]=i;
            resto[i]=y;
            y=producto(y,valor,N);
        }
        assert(y==1);
        u t=resto[s/H];
        for(u a=0;a<(s%H);a++) t=inv2(inv2(t,N),N);
        u w=(t-1)/3;
        assert(w%9==0 || w%9==1 || w%9==3 || w%9==6 || w%9==7);
        for(u j=0;2*j+r<L;j++){
            filtro[w%filtro.size()]=1;
            prohibidas[w]=j;
            w=(4*w+1)%C;
        }
        u a=1;
        for(u i=0;i<L;i++){
            pares[i]=a;triples[i]=3*a%C;a=inv2(a,C);
        }
        for(u d=r-1;d<L;d++) {
            if(r==3){
                for(u a=1;a<d;a++) visita((pares[a]+triples[d])%C,d);
            } else {
                for(u b=2;b<d;b++){
                    u z=(triples[b]+3*triples[d])%C;
                    for(u a=1;a<b;a++){
                        u x=pares[a]+z; if(x>=C)x-=C;
                        visita(x,d);
                    }
                }
            }
        }
        // Verifica las cinco clases módulo 9 recorriendo la vuelta
        // inversa pequeña. Cada paso s consume el bit s, desde el cero.
        u mascaras[9]={};
        u p=0,total=0;
        for(int i=0;i<9;i++) {
            for(int j=0;j<64;j++) {
                if(p==0||p==1||p==3||p==6||p==7)mascaras[i]|=u(1)<<j;
                p=(7*(p+8))%9; // (p-1)/4 mod 9
            }
        }
        for(u i=0;i<bits.size();i++) {
            u m=mascaras[i%9];
            if(64*(i+1)>C)m&=(u(1)<<(C%64))-1;
            assert((bits[i]&m)==m);
            total+=__builtin_popcountll(m);
        }
        assert(total==5*(C/9));
        cout<<q<<' '<<r<<' '<<L<<' '<<testigo<<' '<<(t-1)/3<<' '<<total<<' '<<cuenta<<endl;
    }

    void marca(u a,u b) {
        u i=a/64,j=b/64;
        u x=~u(0)<<(a%64),y=~u(0)>>(63-b%64);
        if(i==j){bits[i]|=x&y;return;}
        bits[i]|=x;bits[j]|=y;
        for(u k=i+1;k<j;k++)bits[k]=~u(0);
    }
    void visita(u x,u d) {
        cuenta++;
        if(filtro[x%filtro.size()]) {
            auto p=prohibidas.find(x);
            assert(p==prohibidas.end() || d+1+2*p->second>=L);
        }
        // Comprueba (1+3x)·4^i ≡ 4^(-Hj) mod N, de donde s=i+Hj.
        u i=baja[x%H], f=producto(1+3*x,cuartas[i],N);
        u j=alta[(f-1)/(3*H)];
        assert(resto[j]==f);
        u s=i+H*j,e=s+(L-d-1)/2;
        if(e<C)marca(s,e);
        else {marca(s,C-1);marca(0,e-C);}
    }
};
int main() {
    int q,r;u L,s;
    while(cin>>q>>r>>L>>s) {Prueba p(q,r,L,s);}
}
