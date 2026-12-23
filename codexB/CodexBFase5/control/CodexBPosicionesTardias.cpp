// Codex B · Precios exactos en los últimos 48 niveles de la vuelta.
// Desde dos a cuatro impares. Nunca se materializa el origen gigante.
#include "CodexBVueltaDeCopias.hpp"

struct Maximos {
    static constexpr I margen=48;
    I alto=0,ultimo=0;
    vector<pair<I,I>> lista;
    void filtra(){
        ultimo=alto;
        lista.erase(remove_if(lista.begin(),lista.end(),[this](const auto& p){
            return p.second<=alto-margen;
        }),lista.end());
    }
    inline void recibe(I s,I c){
        if(c<=alto-margen)return;
        if(c>alto){
            alto=c;
            if(alto-ultimo>=margen)filtra();
        }
        lista.emplace_back(s,c);
    }
    // En un tramo sin inicios el precio aumenta dos por posición.
    // Sólo sus 48 últimas casillas pueden quedar en la lista final.
    void recta(I s,I c,I fin){
        for(I j=max(s,fin-margen);j<fin;j++)recibe(j,c+2*(j-s));
    }
    void dos(int e,I B){
        Vuelta v(e);
        const I C=v.C;
        vector<pair<I,I>> p;
        I x=1;
        for(I g=1;g<B;g++) {
            x=(x%2 ? x+C:x)/2;
            p.emplace_back(v.inicio(x),g+1);
        }
        sort(p.begin(),p.end());
        I c=2*C+B;
        for(auto [s,a]:p)c=min(c,a+2*(C-s));
        I pos=0;
        for(auto [s,a]:p){
            recta(pos,c,s);
            c=min(c+2*(s-pos),a);
            pos=s;
        }
        recta(pos,c,C);
    }
};

int main(){
    int q,r;
    I B;
    while(cin>>q>>r>>B){
        assert(q>=13 && q<=18 && r>=2 && r<=4);
        Maximos m;
        if(r==2) m.dos(q+r-1,B);
        else {
            Barrido b(q,r,B,false);
            b.recorre([&](I s,I c){m.recibe(s,c);});
        }
        if(m.alto>B){cerr<<"Cota insuficiente "<<B<<" < "<<m.alto<<endl;return 1;}
        m.filtra();
        cout<<q<<' '<<r<<' '<<B<<' '<<m.alto<<' '<<m.lista.size()<<'\n';
        for(auto [s,c]:m.lista)cout<<s<<' '<<c<<'\n';
        cout.flush();
    }
}
