// Segundo cotejo. Resolver por progresiones afines los primeros doce
// pasos de todos los impares. Desde entonces recorrer sólo las colas
// que aún están a la altura del origen. Se registra el menor visitante
// del vecino derecho sin necesitar que sea el socio elegido en la tabla.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

using N = std::uint64_t;
using I = unsigned;
constexpr N tope = N(1)<<62;
constexpr I k = 12;
constexpr N periodo = N(1)<<k;

struct Caso { N r, t, a, d, w, y; };
struct Banda {
    N izq, fin, a;
    I id;
    bool vecino;
};
struct Dato {
    N z=tope;
    I j=0, w=0;
    void recibir(N v, I tiempo, I peso) {
        if (v<z || (v==z && tiempo<j)) {
            z=v;
            j=tiempo;
            w=peso;
        }
    }
};

constexpr I ancho = 1<<22;
I indice(N n) {
    if (n < (N(1)<<38)) return n>>16;
    if (n < (N(1)<<53)) return ancho+(n>>31);
    return 2*ancho+(n>>40);
}

int main(int argc,char** argv) {
    assert(argc==2);
    int hilos=std::stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    std::vector<Caso> casos;
    std::vector<Banda> objetivos;
    Caso c;
    N limite=0;
    while (std::cin>>c.r>>c.t>>c.a>>c.d>>c.w>>c.y) {
        assert(c.a>2 && c.y>c.a && c.y<(N(1)<<35));
        I i=casos.size();
        casos.push_back(c);
        limite=std::max(limite,c.a);
        // Los intervalos se generan desde los dos extremos, ambos inclusivos.
        N l=c.y,r=c.y;
        for (I h=0;l<tope;++h) {
            if (h==1) {
                objetivos.push_back({r,r,c.a,i,true});
                objetivos.push_back({l,r-1,c.a,i,false});
            } else objetivos.push_back({l,std::min(r,tope-1),c.a,i,false});
            l=2*l+r+1;
            r=3*r+2;
            assert(r>=l);
        }
    }
    assert(std::cin.eof() && limite>periodo);
    std::sort(objetivos.begin(),objetivos.end(),[](const Banda& a, const Banda& b) {
        return a.izq<b.izq;
    });

    // Para las colas bastan tres escalas. Se admiten varias bandas por casilla.
    std::vector<I> inicios(3*ancho+1,0);
    for (Banda b:objetivos) {
        assert(b.fin<tope);
        for (I i=indice(b.izq);i<=indice(b.fin);++i) ++inicios[i+1];
    }
    for (I i=1;i<inicios.size();++i) inicios[i]+=inicios[i-1];
    auto cursor=inicios;
    std::vector<Banda> tabla(inicios.back());
    for (Banda b:objetivos)
        for (I i=indice(b.izq);i<=indice(b.fin);++i) tabla[cursor[i]++]=b;

    N pendientes=0,pasos=0;
    std::vector<std::vector<Dato>> salidas(hilos,std::vector<Dato>(casos.size()));
    #pragma omp parallel for num_threads(hilos) schedule(dynamic) reduction(+:pendientes,pasos)
    for (N u=1;u<periodo;u+=2) {
        auto& encontrados=salidas[omp_get_thread_num()];
        N b=u,p=periodo;
        I w=0;
        N total=(limite-u-1)/periodo;
        for (I j=1;j<=k;++j) {
            assert(p%2==0);
            if (b%2) {
                b+=b/2+1;
                p=p/2*3;
                ++w;
            } else {
                b/=2;
                p/=2;
            }
            N ultimo=b+p*total;
            assert(ultimo<tope);
            for (const Banda& o:objetivos) {
                if (o.izq>ultimo) break;
                if (o.fin<b) continue;
                N q=o.izq<=b ? 0 : (o.izq-b-1)/p+1;
                if (q>total || b+p*q>o.fin) continue;
                N z=u+periodo*q;
                if (z>=o.a) continue;
                assert(o.vecino);
                encontrados[o.id].recibir(z,j,w);
            }
        }
        if (b<u && p<=periodo) continue;
        for (N q=0;q<=total;++q) {
            N x=b+p*q,z=u+periodo*q;
            if (x<z || z==1) continue;
            ++pendientes;
            I acum=w,n=k;
            while (x>=z) {
                assert(n<20000 && x!=z);
                ++n;
                N par=x/2;
                if (x&1) {
                    ++acum;
                    x=par*3+2;
                } else x=par;
                assert(x<tope);
                I i=indice(x);
                for (I s=inicios[i];s<inicios[i+1];++s) {
                    const Banda& o=tabla[s];
                    if (z<o.a && o.izq<=x && x<=o.fin) {
                        assert(o.vecino);
                        encontrados[o.id].recibir(z,n,acum);
                    }
                }
            }
            pasos+=n-k;
        }
    }
    for (I i=0;i<casos.size();++i) {
        Dato d;
        for (const auto& fila:salidas) d.recibir(fila[i].z,fila[i].j,fila[i].w);
        assert(d.z<casos[i].a);
        Caso f=casos[i];
        std::cout<<f.r<<','<<f.t<<','<<f.a<<','<<f.d<<','<<f.w<<','<<f.y<<",0,"
                 <<d.z<<','<<d.j<<','<<d.w<<'\n';
    }
    std::cerr<<objetivos.size()<<' '<<pendientes<<' '<<pasos<<'\n';
}
