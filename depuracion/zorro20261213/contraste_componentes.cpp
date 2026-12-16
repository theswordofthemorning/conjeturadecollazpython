// Cada nodo de bajada pertenece al primer lado que lo visita.
// Las uniones por tamaño producen un árbol binario para cada componente.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Natural = std::uint64_t;
struct Bosque {
    std::vector<int> tamano, grupo, minimo, arriba, fecha;
    explicit Bosque(int n): tamano(n,1), grupo(n), minimo(n), arriba(n,-1), fecha(n) {
        std::iota(grupo.begin(),grupo.end(),0);
        for (int i=0; i<n; ++i) minimo[i]=i/2;
        minimo.reserve(2*minimo.size());
        arriba.reserve(2*arriba.size());
        fecha.reserve(2*fecha.size());
    }
    int buscar(int i) {
        if (tamano[i]>0) return i;
        int j=buscar(-tamano[i]-1);
        tamano[i]=-1-j;
        return j;
    }
    void sumar(int u, int v) {
        int a=buscar(u), b=buscar(v);
        if (a==b) return;
        if (tamano[a]<tamano[b]) std::swap(a,b);
        tamano[a]+=tamano[b];
        tamano[b]=-1-a;
        int z=static_cast<int>(minimo.size()), x=grupo[a], y=grupo[b];
        grupo[a]=z;
        arriba[x]=arriba[y]=z;
        minimo.push_back(std::min(minimo[x],minimo[y]));
        fecha.push_back(u/2);
        arriba.push_back(-1);
    }
    void resolver(int L) {
        // Si el mínimo no disminuye al subir al padre, la pregunta es idéntica.
        for (int i=static_cast<int>(arriba.size())-1; i>=0; --i) {
            int f=arriba[i];
            if (f<0) arriba[i]=L;
            else arriba[i]=minimo[f]<minimo[i] ? fecha[f] : arriba[f];
        }
    }
};

struct Sitios {
    std::vector<int> cerca;
    std::unordered_map<Natural,int> lejos;
    Bosque bosque;
    explicit Sitios(int h): cerca(Natural(1)<<(h+8),-1), bosque(4<<h) {}
    int primero(Natural a,int lado) {
        if (a>=cerca.size()) {
            auto [it,nuevo]=lejos.emplace(a,lado);
            return nuevo ? -1 : it->second;
        }
        int antiguo=cerca[a];
        if (antiguo==-1) cerca[a]=lado;
        return antiguo;
    }
    void recorrer(Natural a,int lado) {
        int p=primero(a,lado);
        if (p!=-1) {
            if (p!=lado) bosque.sumar(lado,p);
            return;
        }
        if (a==1) return;
        if (a%3==2) recorrer((2*a-1)/3,lado);
        if (!(a&1)) {
            recorrer(a>>1,lado);
            return;
        }
        if ((a&3)==1) recorrer((3*a+1)/4,lado);
        int signo=1;
        Natural u=a+1;
        while (!(u&1)) {
            u>>=1;
            signo=4-signo;
        }
        if ((u&3)==Natural(signo)) recorrer(a>>1,lado);
    }
};

int main(int argc, char **argv) {
    if (argc!=3) throw std::invalid_argument("h H");
    int h=std::stoi(argv[1]), H=std::stoi(argv[2]);
    if (h<1 || h>21 || H<0 || H>40) throw std::invalid_argument("dominio");
    int N=1<<h, L=2*N;
    Sitios sitio(h);
    for (int i=0; i<2*L; ++i) {
        Natural a=9ULL*(i/2)+2;
        if (i&1) a=9*a+2;
        for (int j=0; j<=H; ++j) {
            sitio.recorrer(a,i);
            a=(a+(a&1)*(2*a+1))>>1;
        }
    }
    sitio.bosque.resolver(L);
    const auto &r=sitio.bosque.arriba;
    for (int k=N; k<L; ++k) {
        if (r[2*k]>k || r[2*k+1]>k)
            std::cout<<k<<" "<<r[2*k]<<" "<<r[2*k+1]<<"\n";
    }
}
