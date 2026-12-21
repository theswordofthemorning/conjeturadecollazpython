// Codex B. Se recorre la clase binaria inicial completa. La alarma de
// encuentro utiliza los destinos futuros de W y no preimágenes.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <algorithm>
#include <string>
using namespace std;
using U=uint64_t;
using V=__uint128_t;
U x,w;
constexpr int s=24, h=8;
constexpr U M=1<<s, B=1<<h, mask=65535;

struct Recta{U a,c,q;};
Recta bloque[B];
bool alerta[mask+1];
U cuenta[4000];
U retraso=0,ejemplo=0;

template<class T> T paso(T a){return a/2+(a%2?a+1:0);}

bool alto(U z){
    for(int i=0;i<h;i++){
        z=paso(z);
        if(z<x)return false;
    }
    return true;
}
void preparar(){
    U t=w;
    for(int i=0;i<h;i++){alerta[t&mask]=true;t=paso(t);}
    for(U v=0;v<B;v++){
        U p=v,r=p+B;
        for(int i=0;i<h;i++){
            p=paso(p);r=paso(r);
        }
        U a=0,b=x;
        assert(!alto(v)&&alto(v+B*b));
        while(a+1<b){
            U c=(a+b)/2;
            if(alto(v+c*B))b=c;
            else a=c;
        }
        assert(!alto(v+B*a)&&alto(v+B*b)&&r>p);
        bloque[v]={r-p,p,b};
    }
}
void alarma(V z,V c){
    for(int i=0;i<h;i++){
        z=paso(z);
        assert(z!=w);
    }
    assert(z==c);
}

U parada(V z){
    int i=s;
    for(;;){
        assert(z>=x&&z<(V(1)<<118)&&i+h<4000);
        Recta a=bloque[U(z)%B];
        V q=z/B;
        V c=a.c+q*a.a;
        if(alerta[U(c)&mask])alarma(z,c);
        if(q<a.q)return i;
        z=c;i+=h;
    }
}

int main(int argc,char**argv){
    assert(argc==3);
    x=stoull(argv[1]);w=stoull(argv[2]);
    assert(x>M&&x<(1ull<<40)&&w>=x&&w<(1ull<<43));
    preparar();
    U total=0;
    // La interpolación entre dos extremos da la pendiente exacta a cada fecha.
    for(U v=0;v<M;v++){
        U a=v,b=v+M,l=(v==0),r=(x-1-v)/M;
        for(int i=1;i<=s;i++){
            a=paso(a);b=paso(b);
            assert(b>a);
            U d=b-a;
            if(a<=w&&(w-a)%d==0){
                U q=(w-a)/d;
                assert(q>r||v+M*q==0);
            }
            if(a<x)l=max(l,(x-1-a)/d+1);
        }
        if(l>r)continue;
        U m=b-a;
        assert(V(a)+V(m)*r<(V(1)<<62));
        for(U q=l,z=a+m*l;q<=r;q++,z+=m){
            U i=parada(z);
            cuenta[i]++;
            if(i+h>retraso){
                V a=z;
                U j=s;
                do{a=paso(a);j++;}while(a>=x&&j<i+h);
                assert(a<x&&j>i&&j<=i+h);
                if(j>retraso){
                    retraso=j;ejemplo=v+M*q;
                }
            }
        }
        total+=r+1-l;
    }
    cout<<x<<','<<w<<",0,"<<x-1<<'\n';
    int i=s;
    for(;total;i+=h){
        assert(i<4000&&total>=cuenta[i]);
        if(i%s==0)cout<<x<<','<<w<<','<<i<<','<<total<<'\n';
        total-=cuenta[i];
    }
    cout<<x<<','<<w<<','<<((i+s-1)/s)*s<<",0\n";
    U y=ejemplo;
    assert(y&&y<x);
    V z=y;int j=0;
    do{assert(z<(V(1)<<122));z=paso(z);j++;}while(z>=x&&j<i);
    assert(z<x&&j>i-h&&j<=i&&U(j)==retraso);
    cerr<<x<<','<<y<<','<<j<<','<<i<<'\n';
    return 0;
}
