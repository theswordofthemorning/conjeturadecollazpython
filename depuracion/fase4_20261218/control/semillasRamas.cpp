// Primer recorrido. Cortar la ruta inversa al consumir el peso del
// destino. Las continuaciones que mejoran cada pendiente 2^e son
// independientes del padre. Sólo quedan traslaciones módulo 3^p.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace SemillasRamas {
using N=std::uint64_t;
using Lista=std::array<std::vector<int>,15>;
using Grupo=std::array<Lista,3>;

struct Regla {
    std::array<N,18> tres{};
    std::array<N,26> inverso{};
    // Para e, clase inicial de la semilla módulo 9 y tritos extra
    // se guarda la lista de restos que se trasladará en t.
    std::array<std::array<Lista,9>,10> pasos;

    void cruzar(int e,int l,int p,N c) {
        if(tres[p]>(N(1)<<(e+l))) {
            int a=std::max(0,p-2);
            N M=tres[p];
            N u=(c%M*inverso[l])%M;
            if(a) pasos[e][u%9][a].push_back(int((u/9*inverso[16+e])%tres[a]));
            else for(N r=u;r<9;r+=M) pasos[e][r][0].push_back(0);
            return;
        }
        if(p==16 || (N(1)<<(e+l+16-p))>=tres[16]) return;
        cruzar(e,l+1,p,2*c);
        cruzar(e,l+1,p+1,2*c+tres[p]);
    }

    Regla() {
        tres[0]=1;
        for(unsigned i=1;i<tres.size();++i)tres[i]=3*tres[i-1];
        inverso[0]=1;
        for(unsigned i=1;i<inverso.size();++i) {
            N u=inverso[i-1];
            inverso[i]=(u+(u%2)*tres[16])/2;
        }
        for(int e=0;e<10;++e) {
            cruzar(e,0,0,0);
            for(auto& fila:pasos[e]) for(auto& v:fila) {
                std::sort(v.begin(),v.end());
                v.erase(std::unique(v.begin(),v.end()),v.end());
            }
        }
    }

    void continuar(N v,int e,Lista& f) const {
        const auto& opciones=pasos[e][v%9];
        if(!opciones[0].empty()) {f[0].push_back(0); return;}
        N u=((v/9)%tres[14])*inverso[16+e];
        for(int a=1;a<=14;++a) {
            if(opciones[a].empty())continue;
            int alto=int(tres[a]),resto=int(u%alto);
            for(int i:opciones[a]) f[a].push_back(i>=resto ? i-resto : i-resto+alto);
        }
    }

    void cortar(N r,N y,int faltan,int l,Lista& f) const {
        if(!f[0].empty())return;
        N c=tres[faltan]<<l;
        if(c<65536 || (c==65536 && y<r)) {
            f[0].push_back(0);
            return;
        }
        if(!faltan) {
            assert(l>=16 && l<=25);
            continuar(y,l-16,f);
            return;
        }
        // Tras las inversiones restantes la pendiente será al
        // menos 2^(l+faltan-16). Sólo son viables e de 0 a 9.
        if(l+faltan>25 || y%3==0)return;
        for(int i=(y%3==2?1:2);l+i+faltan-1<=25;i+=2)
            cortar(r,((y<<i)-1)/3,faltan-1,l+i,f);
    }

    Grupo clases(N r) const {
        int w=0;
        N y=r;
        for(int i=0;i<16;++i) {
            w+=int(y%2);
            y=y%2?(3*y+1)/2:y/2;
        }
        assert(y%3 && w>=11);
        Grupo f;
        cortar(r,y/3,w-1,0,f[0]);
        cortar(r,3*y+y%3,w+1,0,f[1]);
        cortar(r,y,w,0,f[2]);
        return f;
    }
};
}
