// Ternas de los diez padres con peso 11 y centro de resto dos en fecha 16.
// Se comparten las palabras de cruce. Los primeros nueve dígitos seleccionan
// una lista corta y los demás se tratan por unión exacta de clases.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <vector>

using namespace std;
using N=uint64_t;
using A=__uint128_t;
using I=uint32_t;
using Totales=array<N,25>;
constexpr int corte=9;
constexpr I ancho=19683;
constexpr N paso=589824;
array<N,40> tres{1};
array<N,65> inv2{};
int tope,fin;
N modulo;
constexpr I mascara=(I(1)<<24)-1;

struct Continuaciones {
    vector<uint8_t> primero;
    vector<vector<I>> alto;
    Totales numero{};
    void iniciar() {
        primero.resize(ancho,99);
        alto.resize(ancho);
    }
    void generar(int l,int q,N c) {
        if ((N(1)<<l)<tres[q+2]) {
            // Sólo puede cruzar después de la última inversión impar.
            assert(q>0 && (N(1)<<(l+1))>tres[q+2]);
            ++numero[q];
            N a=c%tres[q];
            if (q<=corte) {
                for (;a<ancho;a+=tres[q]) primero[a]=min(primero[a],uint8_t(q));
            } else {
                assert(a/ancho<=mascara);
                alto[a%ancho].push_back((I(q)<<24)|I(a/ancho));
            }
            return;
        }
        if (q==tope) return;
        for (int i=l+1;i<=fin+q+1;++i) {
            // U=2^(16+l) (t-c)/3^q. Agrupar todas las letras pares
            // hasta la próxima impar. El signo del desplazamiento es positivo.
            N u=(inv2[16+i]%tres[tope-q])*tres[q];
            generar(i,q+1,(c+u)%modulo);
        }
    }
};
array<Continuaciones,20> listas;

struct Raiz {
    int l;
    I bajo,alto,lado;
};
struct Padre {
    N r,y;
    vector<Raiz> raices;
    Totales centro{},union_c{},crudos{},primera{};
    N anterior;
    Padre(N n,N previas):r(n),y(n),anterior(previas) {
        int w=0;
        for (int j=0;j<16;++j) {
            w+=int(y%2);
            y=(y%2 ? 3*y+1 : y)/2;
        }
        assert(w==11 && y%3==2 && y/3<r && tres[12]<paso);
    }
    void invertir(N x,int k,int e,I lado) {
        N p=tres[e]<<k;
        if (p<=paso) assert(p==paso && x>=r);
        if (e==0) {
            int l=k-16;
            assert(4<=l && l<=fin && x<(N(1)<<k));
            N a=N((A(modulo-x%modulo)*inv2[k])%modulo);
            raices.push_back({l,I(a%ancho),I(a/ancho),lado});
            return;
        }
        if (x%3==0) return;
        for (int i=1+(x%3==1);i<=16+fin-k-e+1;i+=2) {
            assert((x<<i)%3==1);
            invertir(((x<<i)-1)/3,k+i,e-1,lado);
        }
    }
    void abrir() {
        for (int q=1;q<=tope;++q) {
            N e=N(1)<<(63-__builtin_clzll(tres[q+2]));
            // El borde estricto vale desde el representante inicial en ambos sitios.
            assert(A(e)*paso*y<A(r)*tres[13]*tres[q+2]);
            assert(A(e)*paso*(3*y+2)<A(r)*tres[14]*tres[q+2]);
        }
        invertir(y,0,13,0);
        invertir(3*y+2,0,14,1);
        primera.fill(modulo);
        for (auto v:raices)
            for (int j=1;j<=tope;++j) crudos[j]+=listas[v.l].numero[j];
    }
    void medir(vector<I>& pesos) {
        // Cada marca tiene un bit de centro y un bit de unión. Mientras se pasa
        // de una longitud a otra se copia por períodos, siempre sin solapar.
        vector<uint8_t> marcas(tres[tope-corte]);
        array<vector<I>,25> eventos;
        bool proyeccion=!pesos.empty();
        for (I a=0;a<ancho;++a) {
            for (int q=corte+1;q<=tope;++q) eventos[q].clear();
            int c=99,u=99;
            for (auto v:raices) {
                I b=(a+ancho-v.bajo)%ancho;
                int z=listas[v.l].primero[b];
                if (!v.lado) c=min(c,z);
                u=min(u,z);
            }
            if (c<=corte) ++centro[c];
            if (u<=corte) ++union_c[u];
            if (c<=corte) continue;
            for (auto v:raices) {
                I b=(a+ancho-v.bajo)%ancho;
                I corr=v.alto+(a<v.bajo);
                for (I item:listas[v.l].alto[b]) {
                    int q=int(item>>24);
                    I i=((item&mascara)+corr)%I(tres[q-corte]);
                    eventos[q].push_back((i<<1)|v.lado);
                }
            }
            marcas[0]=u<=corte ? 1 : 0;
            N lista=1;
            for (int q=corte+1;q<=tope;++q) {
                if (eventos[q].empty() && !(q==14 && proyeccion)) continue;
                while (lista<tres[q-corte]) {
                    copy_n(marcas.begin(),lista,marcas.begin()+lista);
                    copy_n(marcas.begin(),lista,marcas.begin()+2*lista);
                    lista*=3;
                }
                for (I valor:eventos[q]) {
                    I i=valor>>1;
                    auto &s=marcas[i];
                    if (!(valor&1) && !(s&2)) {
                        s|=2;
                        ++centro[q];
                    }
                    if (!(s&1)) {
                        s|=1;
                        ++union_c[q];
                        N t=a+N(ancho)*i;
                        primera[q]=min(primera[q],t);
                        if (q>14 && proyeccion) {
                            auto &f=pesos[t%tres[14]];
                            assert(f>=tres[tope-q]);
                            f-=I(tres[tope-q]);
                        }
                    }
                }
                if (q==14 && proyeccion)
                    for (N i=0;i<lista;++i)
                        if (!marcas[i]) pesos[a+ancho*i]=I(tres[tope-14]);
            }
        }
        for (int q=0;q<=tope;++q) {
            if (q<=corte) {
                assert(centro[q]%tres[corte-q]==0 && union_c[q]%tres[corte-q]==0);
                centro[q]/=tres[corte-q];
                union_c[q]/=tres[corte-q];
            }
            N antes=q ? 3*union_c[q-1] : 0;
            N nuevo=union_c[q];
            if (q) {
                centro[q]+=3*centro[q-1];
                union_c[q]+=antes;
            }
            assert(centro[q]<=union_c[q] && union_c[q]<=tres[q] && nuevo<=crudos[q]);
            if (q==14) assert(union_c[q]==anterior);
            cout<<r<<','<<q<<','<<centro[q]<<','<<union_c[q]-centro[q]<<','
                <<tres[q]-union_c[q]<<','<<nuevo<<','<<crudos[q]<<',';
            if (q>corte && primera[q]<modulo) cout<<primera[q];
            cout<<'\n';
        }
        if (proyeccion) {
            N suma=0;
            for (I x:pesos) suma+=x;
            assert(suma+union_c[tope]==modulo);
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=5) {
        cerr<<"Uso exceso padres_tres qmax cuantos archivo_pesos\n";
        return 2;
    }
    int cuantos=stoi(argv[3]);
    tope=stoi(argv[2]);
    if (tope<14 || tope>24 || cuantos<1 || cuantos>10) throw invalid_argument("Fuera de rango");
    for (size_t j=1;j<tres.size();++j) tres[j]=3*tres[j-1];
    modulo=tres[tope];
    assert(tres[corte]==ancho);
    inv2[0]=1;
    for (int i=1;i<65;++i)
        inv2[i]=(inv2[i-1]+(inv2[i-1]&1)*modulo)/2;
    fin=63-__builtin_clzll(tres[tope+2])-tope;
    vector<tuple<N,N,N>> orden;
    ifstream entrada(argv[1]);
    N a,k,c,d,e;
    while (entrada>>a>>k>>c>>d>>e)
        orden.emplace_back(k*(tres[14]-c-d-e),a,c+d+e);
    sort(orden.begin(),orden.end());
    assert(orden.size()==6800 && get<1>(orden[0])==212383);
    for (int l=4;l<=fin;++l) {
        listas[l].iniciar();
        listas[l].generar(l,0,0);
        cerr<<"Palabras listas para l="<<l<<"\n";
    }
    cout<<"padre,q,centro,doble_sin_centro,vivos,ganados,brutos,primer_t_desde_10\n";
    for (int i=0;i<cuantos;++i) {
        auto [peso,n,v]=orden[i];
        Padre p(n,v);
        p.abrir();
        vector<I> pesos(i ? 0 : tres[14]);
        p.medir(pesos);
        if (!i) {
            ofstream f(argv[4],ios::binary);
            for (I x:pesos) for (int s=0;s<32;s+=8) f.put(char((x>>s)&255));
            assert(f);
        }
        cout.flush();
        cerr<<"Padre "<<n<<" cotejado en q=14\n";
    }
}
