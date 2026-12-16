// Contraste independiente por bloques. Cada representante se itera desde cero.
// En comprobación directa se buscan los cuatro presupuestos en todas sus extensiones.
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>

using N = std::uint64_t;
using G = __uint128_t;
N tres[36];
int H;
int extra[] = {0,1,3,4,6,7};

bool directo(N n, N y, int k, int j, int e) {
    if (y<n && (G(tres[e])<<j)<=(G(tres[k])<<H)) return true;
    if (!e || y%3==0) return false;
    for (int i=(y%3==1); j+i+e<=H+extra[k]; i+=2) {
        G x=G(y)<<(i+1);
        assert(x%3==1 && x/3<=std::numeric_limits<N>::max());
        if (directo(n,x/3,k,j+i+1,e-1)) return true;
    }
    return false;
}

struct Caminos {
    N n;
    bool hay[9]{};
    bool base=false;

    void ver(N y, int j, int e) {
        if ((G(tres[e])<<j)<=(G(9)<<H)) {
            assert(y<n || (G(tres[e])<<j)==(G(9)<<H));
            if (y<n) { base=true; return; }
        }
        if (!e) {
            assert(j==H+4 && y%2==1);
            // Subir dos pasos impares por separado y comprobar hacia delante.
            int utiles=0;
            for (int r=0;r<9;++r) {
                G z=y+(G(r)<<j);
                if (z%3!=2) continue;
                G x=(2*z-1)/3;
                if (x%3!=2) continue;
                G m=(2*x-1)/3;
                assert(m>0 && m<n+(G(9*r)<<H));
                assert(m%2==1 && (3*m+1)/2==x && x%2==1 && (3*x+1)/2==z);
                hay[r]=true;
                ++utiles;
            }
            assert(utiles==1);
            return;
        }
        if (y%3==0) return;
        for (int p=(y%3==1); j+p+e<=H+4; p+=2) {
            G x=G(y)<<(p+1);
            assert(x%3==1 && x/3<=std::numeric_limits<N>::max());
            ver(x/3,j+p+1,e-1);
            if (base) return;
        }
    }
};

int main(int argc, char **argv) {
    assert(argc==3);
    H=std::atoi(argv[1]);
    const int modo=std::atoi(argv[2]);
    assert(H>=16 && H<=30 && (modo==0 || modo==1));
    tres[0]=1;
    for (int j=1;j<36;++j) tres[j]=3*tres[j-1];
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    N b;
    int padres=0;
    while (std::cin>>b) {
        N cuenta[31][11]{};
        for (N n=b;n<(N(9)<<H);n+=589824) {
            N y=n;
            int w=0;
            bool viva=true;
            for (int i=1;i<=H;++i) {
                if (y%2) { ++w; y=3*y+1; }
                y/=2;
                if (tres[w]<(N(1)<<i)) {viva=false;break;}
            }
            if (!viva) continue;
            Caminos c{n};
            c.ver(y,0,w+2);
            int suma=0, mascara=0;
            for (int t=0;t<9;++t) if(c.hay[t]) {++suma;mascara+=1<<t;}
            if (modo==1) {
                for (int k=2;k<=5;++k) for (N t=0;t<tres[k-2];++t) {
                    N x=n+((9*t)<<H);
                    N z=y+t*tres[w+2];
                    bool antes=c.base || (k>=4 && c.hay[t%9]);
                    assert(directo(x,z,k,0,w+k)==antes);
                }
            }
            if (!c.base && suma>1)
                std::cerr<<"varias "<<b<<' '<<n<<' '<<y<<' '<<w<<' '<<mascara<<'\n';
            ++cuenta[w][c.base ? 10 : suma];
        }
        for(int w=0;w<=H;++w) {
            N suma=0;
            for(auto v:cuenta[w]) suma+=v;
            if (!suma) continue;
            std::cout<<b<<' '<<H<<' '<<w;
            for(auto v:cuenta[w]) std::cout<<' '<<v;
            std::cout<<'\n';
        }
        if (++padres%500==0) std::cerr<<padres<<'\n';
    }
}
