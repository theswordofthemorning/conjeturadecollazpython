// Orientación en el bosque de terminales tras contraer la red antigua.
#include "sumideros.hpp"
#include <set>
#include <deque>
using namespace std;

// Mínimo elegido que llega con un coste dado. Los costes vacíos se omiten
// en las consultas mediante un centinela mayor que cualquier marca.
struct Marcas {
    vector<int> valores;
    void poner(size_t d, int v) {
        if(valores.size()<=d) valores.resize(d+1,numeric_limits<int>::max());
        valores[d]=min(valores[d],v);
    }
    void mezclar(const Marcas &otras) {
        for(size_t i=0;i<otras.valores.size();i++) poner(i,otras.valores[i]);
    }
    int coste(int v) const {
        for(size_t i=0;i<valores.size();i++)
            if(valores[i]<v) return static_cast<int>(i);
        return -1;
    }
};
struct Punto {
    N padre=0;
    int marca=-1;
    int altura=-1;
    N salto=0;
    vector<int> filas;
    Marcas marcas;
};
// Cada vértice anterior al siguiente salto, incluido su extremo, queda
// cubierto por el mismo prefijo. Se anota una sola vez al coste mínimo.
template<class F>
void recorrer(N x,const unordered_map<N,Punto> &puntos,F anotar) {
    int coste=0;
    anotar(x,coste);
    while(puntos.at(x).padre) {
        N fin=puntos.at(x).salto;
        coste++;
        while(x!=fin) {
            x=puntos.at(x).padre;
            anotar(x,coste);
        }
    }
}
void visitar(N a, const Calculo &vieja, set<N> &s) {
    bool baja=false;
    if (a>1 && (a%2==0 || permiteV(a))) {
        visitar(a/2,vieja,s); baja=true;
    }
    if (a>1 && a%4==1) {
        visitar((3*a+1)/4,vieja,s); baja=true;
    }
    if (a%3==2) {
        visitar((2*a-1)/3,vieja,s); baja=true;
    }
    if (!baja) {
        auto it=vieja.datos.find(a);
        s.insert(it==vieja.datos.end()?a:it->second.raiz);
    }
}
// Camino simple hasta la pieza elegida por anchura. Cada fila corta un intervalo.
int cubrir(N a, N b, const unordered_map<N,Punto> &puntos,
           const unordered_map<int,vector<N>> &filas) {
    vector<N> izquierda{a}, derecha;
    while (a!=b) {
        if (!a || !b) throw logic_error("árboles separados");
        if (puntos.at(a).altura>=puntos.at(b).altura) {
            a=puntos.at(a).padre;
            izquierda.push_back(a);
        } else {
            derecha.push_back(b);
            b=puntos.at(b).padre;
        }
    }
    izquierda.insert(izquierda.end(),derecha.rbegin(),derecha.rend());
    int coste=0;
    size_t i=0;
    while (i+1<izquierda.size()) {
        size_t fin=i;
        for (int v:puntos.at(izquierda[i]).filas) {
            const auto &fila=filas.at(v);
            size_t j=i;
            while (j+1<izquierda.size() && binary_search(fila.begin(),fila.end(),izquierda[j+1]))
                ++j;
            fin=max(fin,j);
        }
        if (i==fin) throw logic_error("arista descubierta");
        ++coste;
        i=fin;
    }
    return coste;
}

void calcular(int h, const string &ruta) {
    int H=6*h/5, L=2<<h;
    Calculo vieja(h), grande(h+1);
    for(int v=0;v<4*L;v++){
        N a=valor(v);
        for(int i=0;i<=H;i++){
            if(v<2*L) vieja.bajar(a);
            grande.bajar(a);
            a=t(a);
        }
    }
    vieja.resolver();
    grande.resolver();
    for(int v=0;v<2*L;v++) vieja.agregar(v);
    unordered_map<N,Punto> puntos;
    // Cada pieza antigua se representa por su sumidero. Conservar sólo
    // flechas nuevas y sustituir su extremo por la pieza de llegada.
    for(auto &par:grande.datos){
        N a=par.first;
        auto it=vieja.datos.find(a);
        if(it!=vieja.datos.end() && it->second.siguiente) {
            if(it->second.siguiente!=par.second.siguiente) throw logic_error("flecha");
            continue;
        }
        Punto &p=puntos[a];
        N b=par.second.siguiente;
        auto z=vieja.datos.find(b);
        p.padre=z==vieja.datos.end()?b:z->second.raiz;
        if(it!=vieja.datos.end()) p.marca=it->second.primero;
        p.salto=a;
    }
    for(auto &par:puntos) {
        N a=par.first;
        int n=0;
        while(puntos.at(a).padre){
            a=puntos.at(a).padre;
            if (++n>grande.datos.at(par.first).pasos) throw logic_error("ciclo");
        }
        par.second.altura=n;
    }
    unordered_map<int,vector<N>> filas;
    for(int v=2*L;v<4*L;v++) {
        if(v%2==0 && (v/2)%9==2) continue;
        N a=valor(v);
        set<N> s;
        for(int i=0;i<=H;i++){
            visitar(a,vieja,s);
            a=t(a);
        }
        if(s.size()<2)continue;
        int c=0;
        N cima=0;
        for(N x:s) if(!s.count(puntos.at(x).padre)){ ++c; cima=x; }
        if(c!=1) throw logic_error("prefijo desconectado");
        filas[v]=vector<N>(s.begin(),s.end());
        for(N x:s){
            auto &p=puntos.at(x);
            p.filas.push_back(v);
            if(puntos.at(cima).altura<puntos.at(p.salto).altura) p.salto=cima;
        }
    }
    for(auto &par:puntos)
        if(par.second.padre && par.first==par.second.salto) throw logic_error("sin cobertor");
    for(const auto &par:puntos) {
        int v=par.second.marca;
        if(v>=0) recorrer(par.first,puntos,[&](N x,int d) { puntos.at(x).marcas.poner(d,v); });
    }
    unordered_map<int,Marcas> comunes;
    for(const auto &par:filas) {
        Marcas &m=comunes[par.first];
        for(N x:par.second) m.mezclar(puntos.at(x).marcas);
    }
    ofstream salida(ruta+"/"+to_string(h)+".caminos");
    ofstream precios(ruta+"/"+to_string(h)+".costes");
    int casos=0;
    for(int v=L;v<2*L;v++){
        N s=vieja.raiz(v);
        if(puntos.at(s).marca!=v) continue;
        ++casos;
        auto menor=[&](N x){int b=puntos.at(x).marca;return b>=0 && b<v;};
        // Alcanzar la primera marca menor entre los antepasados del árbol.
        int directo=0, flechas=0;
        N z=s;
        while(!menor(z) && puntos.at(z).padre) {
            N fin=puntos.at(z).salto;
            ++directo;
            while(z!=fin && !menor(z)) {z=puntos.at(z).padre; ++flechas;}
        }
        if(!menor(z)) directo=-1;
        // Contraste sin restricción de sentido y a cualquier marca menor.
        deque<N> cola{s};
        unordered_map<N,pair<N,int>> previo;
        previo[s]={0,0};
        unordered_set<int> usados;
        N y=0;
        while(!cola.empty() && !y){
            N x=cola.front();
            cola.pop_front();
            for(int i:puntos.at(x).filas){
                if(!usados.insert(i).second)continue;
                for(N u:filas.at(i)){
                    if(previo.count(u)) continue;
                    previo[u]={x,i};
                    if(menor(u)) {y=u;break;}
                    cola.push_back(u);
                }
                if(y)break;
            }
        }
        vector<pair<N,int>> camino;
        N a=y;
        while(a && a!=s) {
            auto p=previo.at(a);
            camino.emplace_back(a,p.second);
            a=p.first;
        }
        reverse(camino.begin(),camino.end());
        if (y && cubrir(s,y,puntos,filas)!=static_cast<int>(camino.size()))
            throw logic_error("intervalos y anchura discrepan");
        int inverso=puntos.at(s).marcas.coste(v);
        int reunion=-1,compartido=-1,subida=-1;
        auto mejorar=[](int &m,int a,int b) {
            if(b>=0 && (m<0 || a+b<m)) m=a+b;
        };
        recorrer(s,puntos,[&](N x,int d) {
            const auto &p=puntos.at(x);
            if(menor(x)) mejorar(subida,d,0);
            mejorar(reunion,d,p.marcas.coste(v));
            for(int i:p.filas) mejorar(compartido,d+1,comunes.at(i).coste(v));
        });
        int optimo=reunion;
        mejorar(optimo,0,compartido);
        if(subida!=directo || optimo!=(y?static_cast<int>(camino.size()):-1))
            throw logic_error("dos recorridos y anchura discrepan");
        precios<<v<<" "<<inverso<<" "<<reunion<<" "<<compartido<<"\n";
        salida<<v<<" "<<s<<" "<<camino.size()<<" "<<directo<<" "<<flechas<<" "<<puntos.at(s).altura<<" "<<(y?puntos.at(y).marca:-1);
        for(auto [b,f]:camino) salida<<" "<<f<<" "<<b;
        salida<<"\n";
    }
    salida.close();
    precios.close();
    if (!salida || !precios) throw runtime_error("escritura");
    cout<<h<<" "<<casos<<" "<<puntos.size()<<" "<<filas.size()<<endl;
}
int main(int argc,char**argv){
    if(argc!=4) throw invalid_argument("ruta inicio fin");
    int inicio=stoi(argv[2]), fin=stoi(argv[3]);
    if (inicio<13 || fin<inicio || fin>18) throw invalid_argument("alturas");
    for(int h=inicio;h<=fin;++h) calcular(h,argv[1]);
}
