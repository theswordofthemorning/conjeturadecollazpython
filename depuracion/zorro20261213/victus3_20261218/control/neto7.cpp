// Contraste por todos los términos de las palabras de largo 30, seguido de la comparación
// con los certificados antiguos. Los índices a y b indican el parámetro t módulo 2^14 y 3^7.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using N=uint64_t;
using A=__uint128_t;
constexpr N paso=589824, cubo=2187, ancho=16384;
constexpr int minimo=22;
array<N,41> tres{1},inversa{1};
using Forma=pair<int,int>;
using Clave=array<N,3>; // padre, b, forma
using Cuenta=array<N,2>;
const array<Forma,4> formas={{{4,202},{3,53},{2,8},{2,-5}}};
array<vector<N>,4> palabras;

N T(N x) {
    assert(x>0 && x<(UINT64_MAX-1)/3);
    return (x&1 ? 3*x+1 : x)/2;
}
struct Padre {
    N r,y;
    int w=0;
    explicit Padre(N a):r(a),y(a) {
        for (int j=0;j<16;++j) {
            w+=int(y&1);
            y=T(y);
        }
        assert(w>=11 && w<=16 && y%3);
    }
};
int forma(int g,int d) {
    auto i=find(formas.begin(),formas.end(),make_pair(g,d));
    assert(i!=formas.end());
    return int(i-formas.begin());
}
N imagen(N x,int f) {
    auto [g,d]=formas[f];
    assert(x>0 && tres[g]*x>N(max(-d,0)));
    return d>=0 ? tres[g]*x+N(d) : tres[g]*x-N(-d);
}
map<N,Padre> padres;
array<unordered_map<N,vector<pair<N,int>>>,31> entrada;
map<Clave,Cuenta> certificado;
N candidatos=0;
void generar(int j,int w,N e) {
    if (j<30) {
        if (w+29-j>=minimo) generar(j+1,w,e);
        generar(j+1,w+1,3*e+(N(1)<<j));
        return;
    }
    assert(w>=minimo);
    ++candidatos;
    N v=N((A(e)*inversa[w])%tres[w]);
    auto it=entrada[w].find(v%tres[w-7]);
    if (it==entrada[w].end()) return;
    for (auto [r,f]:it->second) {
        N y=imagen(padres.at(r).y,f);
        N b=((v+tres[w]-y%tres[w])%tres[w])/tres[w-7];
        assert(b<cubo);
        N z=y+tres[w-7]*b;
        A num=(A(z)<<30)-e;
        assert((A(z)<<30)>e && num%tres[w]==0);
        N m=N(num/tres[w]);
        assert(0<m && m<r+paso*b);
        auto &par=certificado[{r,b,N(f)}];
        par[0]=par[1] ? min(par[0],m) : m;
        ++par[1];
    }
}

void comprobar(const char *lista,const char *tabla,const char *prefijos) {
    for (unsigned i=1;i<tres.size();++i) tres[i]=tres[i-1]*3;
    for (int i=minimo;i<=30;++i) {
        inversa[i]=1;
        for (int j=0;j<30;++j) inversa[i]=(inversa[i]+(inversa[i]&1)*tres[i])/2;
        assert((A(inversa[i])<<30)%tres[i]==1);
    }
    ifstream archivo(lista);
    N r,a,b,c,d;
    while (archivo>>r>>a>>b>>c>>d) {
        Padre p(r);
        padres.emplace(r,p);
        for (int i=0;i<4;++i) {
            int w=p.w+9+formas[i].first;
            assert(w>=minimo && w<=30);
            entrada[w][imagen(p.y,i)%tres[w-7]].emplace_back(r,i);
        }
    }
    assert(padres.size()==6800);
    generar(0,0,0);
    cout<<"Palabras de largo 30 y peso al menos 22 "<<candidatos<<'\n';
    ifstream t(tabla);
    string s;
    map<Clave,Cuenta> predicho;
    while (getline(t,s)) {
        replace(s.begin(),s.end(),',',' ');
        istringstream fila(s);
        int w,g,h;
        N y,m,n;
        assert(fila>>r>>w>>y>>g>>h>>b>>m>>n);
        assert(padres.at(r).w==w && padres.at(r).y==y);
        bool nuevo=predicho.emplace(Clave{r,b,N(forma(g,h))},Cuenta{m,n}).second;
        assert(nuevo);
    }
    assert(certificado==predicho && certificado.size()==4175);
    ifstream p(prefijos);
    set<array<int,3>> esperados,observados;
    while (getline(p,s)) {
        replace(s.begin(),s.end(),',',' ');
        istringstream fila(s);
        int g,h,k,x;
        assert(fila>>g>>h>>k>>x);
        assert(esperados.insert({forma(g,h),k,x}).second);
    }
    for (int f=0;f<4;++f) {
        for (N x=1;x<=ancho;++x) {
            N u=x,v=imagen(x,f);
            int g=formas[f].first;
            for (int k=1;k<=14;++k) {
                g+=int(v&1)-int(u&1);
                u=T(u);
                v=T(v);
                if (g==0 && u==v) {
                    observados.insert({f,k,int((x-1)%(N(1)<<k)+1)});
                    palabras[f].push_back(x);
                    break;
                }
            }
        }
    }
    assert(observados.size()==728 && esperados==observados);
    cout<<"Transferencias y prefijos cotejados "<<certificado.size()<<' '<<observados.size()<<'\n';
}

using Marcas=array<unsigned char,cubo>;
// Resto b ya impuesto. Sólo se separan las siete cifras restantes del paso 16.
void previo(A x,N n,int k,int e,N u,int bit,Marcas &tabla) {
    if (k+e+7>41) return;
    int q=max(-e,0);
    A p=A(tres[max(e,0)])<<k;
    A base=A(paso)*cubo*tres[q];
    if (p<=base && x<n) {
        for (N i=u;i<cubo;i+=tres[q]) tabla[i]|=static_cast<unsigned char>(bit);
        return;
    }
    if (e==-7) return;
    if (e>0) {
        if (x%3==0) return;
        if (x%3==2) previo((2*x-1)/3,n,k+1,e-1,u,bit,tabla);
    } else {
        N j=0;
        while ((x+j*p)%3!=2) ++j;
        assert(j<3);
        previo((2*(x+j*p)-1)/3,n+j*N(base),k+1,e-1,u+j*tres[q],bit,tabla);
    }
    if (k+e+7<41) previo(2*x,n,k+1,e,u,bit,tabla);
}
N fuera16(const Padre &p,N b) {
    N x=p.y+tres[p.w+2]*b;
    N n=p.r+paso*b;
    Marcas m{};
    previo(x,n,0,p.w+9,0,1,m);
    previo(x/3,n,0,p.w+8,0,2,m);
    previo(3*x+x%3,n,0,p.w+10,0,4,m);
    return count_if(m.begin(),m.end(),[](auto z){return !(z&1) && z!=6;});
}

bool visita(A x,N n,N pasoN,int k,int e) {
    if ((N(1)<<(k+e))>pasoN) return false;
    if ((A(tres[e])<<k)<=pasoN && x<n) return true;
    if (!e || x%3==0) return false;
    // Una o más inversiones, todas pares salvo la última.
    for (int h=(x%3==2 ? 1 : 2);(N(1)<<(k+h+e-1))<=pasoN;h+=2)
        if (visita(((x<<h)-1)/3,n,pasoN,k+h,e-1)) return true;
    return false;
}

int filtro30(N n,N y,int w,N a,N b,int q) {
    N u=(b+tres[q]-a%tres[q])%tres[q];
    N mult=1;
    for (int j=0;j<14;++j) mult=(mult+(mult&1)*tres[q])/2;
    u=u*mult%tres[q];
    assert((a+ancho*u)%tres[q]==b%tres[q]);
    N base=(N(9)<<30)*tres[q];
    n+=u*(N(9)<<30);
    A z=y+A(tres[w+2])*u;
    int e=w+2+q;
    if (visita(z,n,base,0,e)) return 0;
    bool i=visita(z/3,n,base,0,e-1),d=visita(3*z+z%3,n,base,0,e+1);
    return i && d ? 0 : i ? 1 : d ? 2 : 3;
}

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    comprobar(argv[1],argv[2],argv[3]);
    map<pair<N,N>,vector<int>> por_b;
    for (auto [llave,dato]:certificado) por_b[{llave[0],llave[1]}].push_back(int(llave[2]));
    N brutos=0;
    array<N,7> total{},cantidad{};
    array<set<N>,7> alcanzados;
    ofstream salida(argv[4]);
    salida<<"r,b,combinaciones,fuera16";
    for (int q=0;q<=6;++q) salida<<",i"<<q<<",d"<<q<<",libres"<<q;
    salida<<'\n';
    for (auto &[rb,formas_b]:por_b) {
        auto [r,b]=rb;
        const Padre &p=padres.at(r);
        N vivos=fuera16(p,b);
        N mult=1;
        for (int i=0;i<p.w+2;++i) {
            if (mult%3==1) mult+=2*ancho;
            else if (mult%3==2) mult+=ancho;
            mult/=3;
        }
        assert((mult*tres[p.w+2])%ancho==1);
        set<N> posiciones;
        for (int f:formas_b) for (N x:palabras[f])
            posiciones.insert(((x+ancho-p.y%ancho)*mult)%ancho);
        brutos+=posiciones.size();
        array<array<N,4>,7> grupos{};
        if (vivos) for (N a:posiciones) {
            N z=p.y+tres[p.w+2]*a;
            int w=p.w;
            for (int j=0;j<14;++j) {
                w+=int(z&1);
                z=T(z);
            }
            int anterior=3;
            for (int q=0;q<=6;++q) {
                int s=filtro30(r+paso*a,z,w,a,b,q);
                assert(anterior==3 || anterior==s || s==0);
                if (!s) break;
                ++grupos[q][s];
                anterior=s;
            }
        }
        salida<<r<<','<<b<<','<<posiciones.size()<<','<<vivos;
        for (int q=0;q<=6;++q) {
            auto &g=grupos[q];
            N z=g[1]+g[2]+g[3];
            if (z) alcanzados[q].insert(r);
            cantidad[q]+=z;
            total[q]+=z*vivos;
            salida<<','<<g[1]<<','<<g[2]<<','<<g[3];
        }
        salida<<'\n';
    }
    assert(brutos==4322696);
    cout<<"Combinaciones en 2^14 por 3^7 "<<brutos<<'\n';
    for (int q=0;q<=6;++q)
        cout<<"q "<<q<<" padres "<<alcanzados[q].size()<<" ramas "<<cantidad[q]
            <<" combinaciones en 2^14 por 3^14 "<<total[q]<<'\n';
}
