// Codex B. Ensayo directo de q=0 y q=1, con el representante del padre.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using N=uint64_t;
using G=__uint128_t;
using F=pair<G,N>;
constexpr int largo=40;

G pasoT(G x){return x%2?(3*x+1)/2:x/2;}

G doble(int j,N x) {
    G y=x+(N(9)<<j),z=x,firma=0;
    for(int i=0;i<j;i++){z=pasoT(z);y=pasoT(y);}
    for(int i=0;i<largo;i++){
        firma=firma*4+2*(z%2)+y%2;
        z=pasoT(z);y=pasoT(y);
    }
    return firma;
}

void clases(int id,vector<F>& tabla){
    sort(tabla.begin(),tabla.end());
    assert(!tabla.empty());
    array<int,largo+1> n{};
    n[0]=1;
    int record=-1;
    N a=0,b=0;
    for(size_t i=1;i<tabla.size();i++){
        G t=tabla[i-1].first^tabla[i].first;
        assert(t);
        int l=0;
        while(((t>>(2*(largo-1-l)))&3)==0)++l;
        if(l>record){record=l;a=tabla[i-1].second;b=tabla[i].second;}
        ++n[l+1];
    }
    for(int i=1;i<=largo;i++){
        n[i]+=n[i-1];
        cout<<id<<','<<i<<','<<n[i]<<','<<tabla.size()<<'\n';
    }
    assert(size_t(n[largo])==tabla.size());
    cerr<<id<<' '<<record<<' '<<a<<' '<<b<<'\n';
}

int main(int argc,char** argv) {
    assert(argc==4);
    vector<unsigned char> corta(1<<23),alta(1<<18);
    ifstream padres(argv[1]),p(argv[2]),u(argv[3]);
    N a;
    string l,s,t;
    while(p>>a>>l>>s>>t){
        assert(a<corta.size()&&!corta[a]&&l!="0");
        corta[a]=1;
    }
    getline(u,l);
    assert(l=="cabecera,libre,izquierda,derecha");
    int i=0;
    while(getline(u,l)){
        auto h=l.find(',');
        assert(h!=string::npos && stoull(l.substr(0,h))==N(65535)+65536*N(i));
        alta.at(i++)=l[h+1]!='0';
    }
    assert(i==(1<<18) && u.eof() && p.eof());
    vector<F> todos,d23,d34,primero,segundo;
    int r,n=0;
    while(padres>>r) {
        getline(padres,l);++n;
        int j=(r%65536==65535)?34:23;
        for(N q=0;q<(N(1)<<(j-16));q++){
            N x=r+589824*q;
            N v=x% (N(1)<<j);
            if(!(j==23 ? corta[v]:alta[v>>16]))continue;
            F z={doble(j,x),x};
            todos.push_back(z);
            (j==23?d23:d34).push_back(z);
            if(r==212383)primero.push_back(z);
            if(r==262143)segundo.push_back(z);
        }
    }
    assert(n==6800&&padres.eof());
    cout<<"grupo,bits,distintas,total\n";
    clases(0,primero);clases(1,d23);clases(2,segundo);clases(3,d34);clases(4,todos);
}
