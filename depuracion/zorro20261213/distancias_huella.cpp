// Incidencias circulares por terminal. Búsqueda en anchura hasta tocar
// un índice menor. Los dos lados se buscan de manera independiente.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Natural = std::uint64_t;

struct Entrada {
    int vertice, siguiente;
};

struct Grafo {
    std::vector<int> ultimo, inicio, vecino, marca, padre, cola;
    std::unordered_map<Natural,int> grande;
    std::vector<Entrada> aristas;

    explicit Grafo(int h) : ultimo(32<<h), inicio((4<<h)+1),
        vecino(4<<h), marca(4<<h,-1), padre(4<<h) {
        aristas.reserve(24u<<h);
        aristas.push_back({-1,0});
    }
    void insertar(int i, Natural a) {
        // Salvo 1, todos los terminales son 3 módulo 4 y mayores que 3.
        if (a!=1 && (a<4 || a%4!=3)) throw std::logic_error("terminal");
        Natural j=a/4;
        int &p=j<ultimo.size() ? ultimo[j] : grande[j];
        if (p && aristas[p].vertice==i) return;
        if (aristas.size()>=std::numeric_limits<int>::max()) throw std::overflow_error("aristas");
        int n=static_cast<int>(aristas.size());
        if (!p) aristas.push_back({i,n});
        else {
            int f=aristas[p].siguiente;
            vecino[i]=std::min(vecino[i],aristas[f].vertice);
            aristas.push_back({i,f});
            aristas[p].siguiente=n;
        }
        p=n;
    }
    void hojas(int i,Natural a) {
        if (a==1) return insertar(i,a);
        if (a%3==2) hojas(i,(2*a-1)/3);
        if (!(a&1)) return hojas(i,a/2);
        if (a%4==1) hojas(i,(3*a+1)/4);
        Natural b=a+1;
        bool par=true;
        while (b%2==0) {
            par=!par;
            b/=2;
        }
        if (b%4==(par ? 1u : 3u)) hojas(i,(a-1)/2);
        else if (a%3!=2 && a%4==3) insertar(i,a);
    }
    void agregar(int i, Natural a, int H) {
        vecino[i]=i;
        inicio[i]=static_cast<int>(aristas.size());
        hojas(i,a);
        for (int j=1; j<=H; ++j) {
            bool abrir=a%4==3;
            a=a%2 ? 3*(a/2)+2 : a/2;
            if (abrir) hojas(i,a);
        }
        inicio[i+1]=static_cast<int>(aristas.size());
    }
    void buscar(int fuente,int L,int previsto,int dos) {
        int k=fuente/2;
        if (vecino[fuente]/2<k) {
            if (previsto!=k || dos!=k) throw std::logic_error("directo");
            return;
        }
        marca[fuente]=fuente;
        cola.clear();
        cola.push_back(fuente);
        int dosPasos=L, fin=-1;
        for (std::size_t u=0; u<cola.size() && fin<0; ++u) {
            int v=cola[u];
            for (int t=inicio[v]; t<inicio[v+1]; ++t) {
                for (int e=aristas[t].siguiente; e!=t; e=aristas[e].siguiente) {
                    int w=aristas[e].vertice;
                    if (marca[w]==fuente) continue;
                    marca[w]=fuente;
                    padre[w]=v;
                    if (vecino[w]/2<k) {
                        if (!u) dosPasos=std::min(dosPasos,w/2);
                        if (fin<0) fin=w;
                    } else cola.push_back(w);
                }
            }
        }
        if (dosPasos!=dos || ((fin<0)!=(previsto==L))) throw std::logic_error("alcance");
        std::cout<<fuente<<" ";
        if (fin<0) {
            std::cout<<0<<" "<<cola.size()<<"\n";
            return;
        }
        std::vector<int> camino{vecino[fin],fin};
        while (camino.back()!=fuente) camino.push_back(padre[camino.back()]);
        std::cout<<camino.size()-1;
        for (auto it=camino.rbegin()+1; it!=camino.rend(); ++it) std::cout<<" "<<*it;
        std::cout<<"\n";
    }
};

int main(int argc,char **argv) {
    if (argc!=4) throw std::invalid_argument("h H pendientes");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    int N=1<<h, L=2*N;
    Grafo g(h);
    for (int k=0; k<L; ++k) {
        g.agregar(2*k,9ULL*k+2,H);
        g.agregar(2*k+1,81ULL*k+20,H);
    }
    std::ifstream f(argv[3]);
    if (!f) throw std::runtime_error("faltan pendientes");
    int k,x,y,u,v,anterior=N-1;
    while (f>>k>>x>>y>>u>>v) {
        if (k<=anterior || k>=L) throw std::runtime_error("orden");
        anterior=k;
        g.buscar(2*k,L,x,u);
        g.buscar(2*k+1,L,y,v);
    }
    if (!f.eof()) throw std::runtime_error("lectura");
    std::cerr<<h<<" "<<H<<" "<<g.aristas.size()-1<<" incidencias\n";
}
