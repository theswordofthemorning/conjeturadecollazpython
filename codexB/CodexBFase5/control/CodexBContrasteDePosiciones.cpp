// Codex B · Contraste independiente de las posiciones tardías.
// Cubre a precio máximo menos 48 mediante intervalos de bits.
// Para las posiciones restantes minimiza el coste de todas las
// formas que llegan hasta ellas. Cada logaritmo se comprueba.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using Ancho=__uint128_t;
U potencia(U a,U e){U z=1;while(e--)z*=a;return z;}
U mitad(U a,U m){return (a%2?a+m:a)/2;}
U mul(U a,U b,U m){return Ancho(a)*b%m;}

struct Contraste {
    U L,C,N,H,J,corte,total=0;
    vector<U> bits,indice,cuatro,alta,valor;
    vector<U> huecos,precios,mejor;
    vector<unsigned char> mira;

    Contraste(int q,int r,U l,U n):L(l),C(potencia(3,q+r-1)),N(3*C),
        H(potencia(3,10)),J(C/H),corte(L-48),bits((C+63)/64),
        indice(H),cuatro(H),alta(J),valor(J),huecos(n),precios(n),
        mejor(n,L+1),mira(2+C/L){
        assert(13<=q && q<=18 && 2<=r && r<=4 && L>48 && 2*L<C && J*H==C);
        for(U i=0;i<n;i++){
            cin>>huecos[i]>>precios[i];
            U s=huecos[i];
            assert(s<C && (!i || huecos[i-1]<s) && corte<precios[i] && precios[i]<=L);
            mira[s/L]=1;
            if(s>=L)mira[s/L-1]=1;
            else mira[(C-1)/L]=mira[(C-1)/L-1]=1;
        }
        // Se separa 4^{-s} en dos tablas. No se usan los inversos
        // del cálculo original ni su descomposición del exponente.
        U a=1,b=1;
        for(U i=0;i<H;i++){
            indice[((a-1)/3)%H]=i;
            cuatro[i]=b;
            a=mitad(mitad(a,N),N);
            b=(4*b)%N;
        }
        U v=1;
        for(U i=0;i<J;i++){
            assert((v-1)%(3*H)==0);
            alta[(v-1)/(3*H)]=i;
            valor[i]=v;
            v=mul(v,a,N);
        }
        assert(v==1);
        vector<U> inv(L);
        inv[0]=1;
        for(U i=1;i<L;i++)inv[i]=mitad(inv[i-1],C);
        for(U d=r-1;d<L;d++){
            if(r==2) comprueba(inv[d],d);
            else if(r==3) {
                U y=3*inv[d]%C;
                for(U i=1;i<d;i++)comprueba((inv[i]+y)%C,d);
            } else {
                for(U j=2;j<d;j++){
                    U y=(3*inv[j]+9*inv[d])%C;
                    for(U i=1;i<j;i++){
                        U x=inv[i]+y;
                        comprueba(x<C?x:x-C,d);
                    }
                }
            }
        }
        assert(mejor==precios && *max_element(precios.begin(),precios.end())==L);
        // Los únicos ceros son exactamente las casillas declaradas.
        for(auto s:huecos){
            U mascara=U(1)<<(s%64);
            assert(!(bits[s/64]&mascara));
            bits[s/64]|=mascara;
        }
        bits.back()|=~U(0)<<(C%64);
        for(auto x:bits)assert(x==~U(0));
        cout<<q<<' '<<r<<' '<<L<<' '<<C<<' '<<n<<' '<<total<<endl;
    }

    void marca(U a,U b){
        U i=a/64,j=b/64,p=~U(0)<<(a%64),q=~U(0)>>(63-b%64);
        if(i==j){bits[i]|=p&q;return;}
        bits[i]|=p;bits[j]|=q;
        for(U k=i+1;k<j;k++)bits[k]=~U(0);
    }
    void minimiza(U a,U b,U coste){
        auto p=lower_bound(huecos.begin(),huecos.end(),a);
        while(p!=huecos.end() && *p<=b){
            U &u=mejor[p-huecos.begin()];
            u=min(u,coste+2*(*p-a));++p;
        }
    }
    void comprueba(U x,U d){
        total++;
        U i=indice[x%H],v=mul(3*x+1,cuatro[i],N);
        U j=alta[(v-1)/(3*H)];
        // Verificación individual de (1+3x)4^i = 4^(-Hj) mod N.
        assert(valor[j]==v);
        U s=i+H*j;
        if(mira[s/L]){
            U fin=s+(L-d-1)/2;
            minimiza(s,min(fin,C-1),d+1);
            if(fin>=C)minimiza(0,fin-C,d+1+2*(C-s));
        }
        if(d>=corte)return;
        U fin=s+(corte-d-1)/2;
        if(fin<C)marca(s,fin);
        else {marca(s,C-1);marca(0,fin-C);}
    }
};

int main(){
    int q,r;
    U B,L,n;
    while(cin>>q>>r>>B>>L>>n){
        assert(n && B>=L);
        Contraste t(q,r,L,n);
    }
}
