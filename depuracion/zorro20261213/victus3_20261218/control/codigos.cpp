// Igualdad de cada prueba lateral para toda continuación en el código.
// La primera letra es el signo en 16. En cada sitio de resto 1 se
// intercambian el signo y el bit libre antes de hacer el paso de T.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Ancho=__uint128_t;
vector<Ancho> po{1};

struct Precio {
    int w=0,k=0;
    void probar(Precio q){
        if((po[w]<<q.k)<(po[q.w]<<k))*this=q;
    }
    bool pasa(int u,int j)const{
        assert(0<=u && u<int(po.size()) && j<68);
        return (po[u]<<k)>=(po[w]<<j);
    }
};
using Lista=vector<int>;

struct Analisis {
    int m;
    int64_t gastos=0,cola=0;
    vector<Precio> p;
    vector<array<int,2>> hijo;
    vector<string> separa;
    int w;
    Analisis(int d,const vector<Precio>&l,const vector<Precio>&c,const vector<Precio>&r):
        m(po[d]),p(m*2),hijo(m*2){
        for(int i=1;i<m;++i)if(i%3)for(int s=0;s<=1;++s){
            // u=w+s-1. Ambos precios se llevan a exponente u.
            auto &q=p[i*2+s];
            if(s){
                q=c[i];
                Precio v=r[3*i+i%3];
                if(v.w>0)q.probar({v.w-1,v.k});
            } else{
                q=l[i/3];
                if(c[i].w)q.probar({c[i].w-1,c[i].k});
            }
            for(int b=0;b<2;++b){
                int t=(i%3==1?s:b),f=(i%3==1?b:s);
                int y=t?3*i+1:i;
                y=((y+(y%2)*m)/2)%m;
                hijo[i*2+s][b]=y*2+f;
            }
        }
    }
    bool pasa(int c,const string &s){
        int u=w+s[0]-'1',j=16,v=c*2+(s[0]-'0');
        for(size_t t=0;t<s.size();++t) {
            if(t){
                v=hijo[v][s[t]-'0'];
                u+=s[t]-'0';
                ++j;
            }
            if(!p[v].pasa(u,j))return false;
        }
        return true;
    }
    string prueba(Lista grupo,int u,int j,string pref){
        ++gastos;
        if(grupo.size()<=1)return "";
        sort(grupo.begin(),grupo.end());
        grupo.erase(unique(grupo.begin(),grupo.end()),grupo.end());
        if(grupo.size()==1)return "";
        bool vivo=p[grupo[0]].pasa(u,j);
        for(int v:grupo)if(vivo!=p[v].pasa(u,j))return pref;
        if(!vivo)return "";
        // En -1 los unos se quedan en -1, multiplicando el precio
        // corriente por 3/2. Un cero lleva a -1/2 con ambos signos,
        // que coinciden después del siguiente bit.
        if(grupo[0]==(m-1)*2 && p[hijo[grupo[0]][0]].pasa(u,j+1)
            &&p[hijo[grupo[1]][0]].pasa(u,j+1)){
            ++cola;
            return "";
        }
        for(int b=0;b<2;++b){
            Lista hijos;
            for(int v:grupo)hijos.push_back(hijo[v][b]);
            string t=prueba(move(hijos),u+b,j+1,pref+char('0'+b));
            if(!t.empty())return t;
        }
        return "";
    }
    vector<Lista> partir(const Lista& restos){
        for(int s=0;s<2;++s){
            Lista u;
            for(int r:restos)u.push_back(2*r+s);
            string a=prueba(move(u),w-1+s,16,to_string(s));
            if(a.empty())continue;
            separa.push_back(a);
            Lista x,y;
            for(int r:restos)(pasa(r,a)?x:y).push_back(r);
            assert(!x.empty()&&!y.empty());
            auto f=partir(x),g=partir(y);
            f.insert(f.end(),g.begin(),g.end());
            return f;
        }
        return {restos};
    }
};
vector<Precio> siguiente(int d,const vector<Precio>&l){
    int m=int(po[d]);
    vector<Precio> r(m);
    for(int i=1;i<m;++i)if(i%3){
        for(int a=1+(i%3==1); (1<<a)<m;a+=2){
            int j=(((int64_t(i)<<a)-1)/3)%(m/3);
            auto v=l[j];
            r[i].probar({v.w+1,v.k+a});
        }
    }
    return r;
}

int main(int argc,char**argv){
    if(argc!=5 || stoi(argv[2])<1 || stoi(argv[2])>13)return 1;
    for(int i=0;i<39;++i)po.push_back(po.back()*3);
    ifstream f(argv[1]);
    int r,a,b,c,q;
    array<map<int,int>,17> padres;
    while(f>>r>>a>>b>>c>>q){
        int y=r,w=0;
        for(int j=0;j<16;++j){
            w+=y%2;
            y=y%2?(3*y+1)/2:y/2;
        }
        padres[w][r]=y;
    }
    assert(f.eof());
    ofstream detalle(argv[3]),testigos(argv[4]);
    detalle.exceptions(ios::failbit|ios::badbit);
    testigos.exceptions(ios::failbit|ios::badbit);
    detalle<<"D,w,c,primero,cantidad\n";
    testigos<<"D,w,codigo\n";
    cout<<"D,w11,w12,w13,w14,w15,w16,total,piloto,pruebas,colas\n";
    vector<Precio> l(1),centro=siguiente(1,l);
    for(int d=1;d<=stoi(argv[2]);++d){
        auto rr=siguiente(d+1,centro);
        Analisis t(d,l,centro,rr);
        cout<<d;
        int total=0,piloto=0;
        for(int w=11;w<=16;++w){
            t.w=w;
            t.separa.clear();
            map<int,Lista> grupos;
            for(auto [x,y]:padres[w])grupos[y%t.m].push_back(x);
            Lista v;
            for(auto &[c,items]:grupos)v.push_back(c);
            auto res=t.partir(v);
            cout<<','<<res.size();
            total+=int(res.size());
            for(const string &s:set<string>(t.separa.begin(),t.separa.end()))
                testigos<<d<<','<<w<<','<<s<<'\n';
            for(auto &ls:res){
                bool contiene=false;
                int cant=0,primero=589824;
                for(int c:ls){
                    auto &items=grupos.at(c);
                    contiene|=find(items.begin(),items.end(),212383)!=items.end();
                    cant+=int(items.size());
                    primero=min(primero,items[0]);
                }
                if(contiene)piloto=cant;
                for(int c:ls)
                    detalle<<d<<','<<w<<','<<c<<','<<primero<<','<<cant<<'\n';
            }
        }
        assert(piloto>0);
        cout<<','<<total<<','<<piloto<<','<<t.gastos<<','<<t.cola<<endl;
        l=move(centro);
        centro=move(rr);
    }
    detalle.close();
    testigos.close();
}
