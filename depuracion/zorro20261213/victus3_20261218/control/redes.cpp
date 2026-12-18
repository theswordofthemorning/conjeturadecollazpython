// Dos gráficos finitos. No se consulta si una órbita entera alcanza el 1.
// g++ -std=c++17 -O3 redes.cpp -o redes
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using Q=__uint128_t;
static string entero(Q x){
    string a;
    do { a+=char('0'+x%10);x/=10; }while(x);
    reverse(a.begin(),a.end());return a;
}
constexpr I padre=212383, modr=589824;
constexpr U p=1594323;
static U X(I t) { return 574085+p*t; }
static U P(I t) { return padre+U(modr)*t; }
static Q paso(Q y) {
    if (!(y&1)) return y>>1;
    if (y>(numeric_limits<Q>::max()-1)/3) throw overflow_error("paso");
    return (3*y+1)>>1;
}
static Q inversa(Q y){return y%3==2 ? 2*(y/3)+1 : y;}
struct DSU{
    vector<int32_t> r;
    explicit DSU(I n): r(n,-1) {}
    inline I raiz(I a) {
        while(r[a]>=0) {
            I b=I(r[a]);
            if(r[b]<0) return b;
            r[a]=r[b];
            a=I(r[a]);
        }
        return a;
    }
    inline void une(I a,I b) {
        a=raiz(a); b=raiz(b); if(a==b) return;
        if(a>b) swap(a,b);
        r[a]+=r[b]; r[b]=int32_t(a);
    }
    inline I tam(I a) const{return r[a]>=0?0:I(-r[a]);}
};
struct Ficha{
    U n=0,votos=0,mayor=0,minmayor=0,grandes=0,vgrandes=0,vlog=0,med=0;
    void alta(I m,I w,I g,I lg) {
        n++; votos+=w;
        if(w>mayor) {mayor=w;minmayor=m;}
        if(w>=g) {grandes++; vgrandes+=w;}
        if(w>=lg) vlog+=w;
        if(w>=2) med+=w;
    }
    static void cab(const string &tag) {
        for(string s:{"comp","votos","max","min_de_max","comp_g","votos_g","votos_log","votos_ge2"})
            cout<<','<<tag<<'_'<<s;
    }
    void escribe() const {
        for(U x:{n,votos,mayor,minmayor,grandes,vgrandes,vlog,med}) cout<<','<<x;
    }
};
static I g_mas(I n) {I b=I(sqrt(n)); if(U(b)*b>n||U(b+1)*(b+1)<=n) throw logic_error("raiz");return b+1;}
static I g_log(I n) {return 32-__builtin_clz(n);}
struct Finales {
    I mask;
    vector<Q> k;
    vector<I> v;
    explicit Finales(I n) {
        I len=1;
        while(len<=n+n/2) len*=2;
        mask=len-1;
        k.resize(len);v.resize(len);
    }
    inline I pos(Q wide) const {
        U y=U(wide)^U(wide>>64);
        U z=(y^(y>>30))*U(0xbf58476d1ce4e5b9);
        z=(z^(z>>27))*U(0x94d049bb133111eb);
        I i=I(z^(z>>31))&mask;
        while(k[i]!=0 && k[i]!=wide) i=(i+1)&mask;
        return i;
    }
    inline void pon(Q y,I a,DSU &d) {
        I z=pos(y);
        if(k[z]) d.une(a,v[z]); else {k[z]=y;v[z]=a;}
    }
    inline void usa(Q y,I a,DSU &d) const {
        I z=pos(y);
        if(k[z]) d.une(a,v[z]);
    }
};
static void graf(I n,I L,bool lista){
    DSU d(n);
    vector<U> lo(n),rev(n);
    Q pico=0;U solos=0,invsolo=0;
    {
        Finales f(n);
        for(I t=0;t<n;t++){
            Q y=X(t),b=y,c=inversa(y);pico=max(y,pico);
            for(I i=0;i<L;i++){
                y=paso(y); pico=max(y,pico);
                b=min(y,b);
                c=min(inversa(y),c);
            }
            lo[t]=U(b);rev[t]=U(c);
            solos+=b>=P(t); invsolo+=c>=P(t);
            f.pon(y,t,d);
        }
        for(I t=0;t<n;t++){
            Q y=X(t);
            for(I i=0;i<L;i++) {f.usa(y,t,d);y=paso(y);}
        }
    }
    for(I t=0;t<n;t++){
        I a=d.raiz(t);lo[a]=min(lo[a],lo[t]);rev[a]=min(rev[a],rev[t]);
    }
    Ficha total,antes,pend;
    I g=g_mas(n),lg=g_log(n);
    U cuenta=0;
    for(I t=0;t<n;t++){
        I w=d.tam(t);
        if(lista) cout<<"id,"<<t<<','<<d.raiz(t)<<','<<lo[d.raiz(t)]<<','<<rev[d.raiz(t)]<<'\n';
        if(!w) continue;
        total.alta(t,w,g,lg); cuenta+=w;
        if(lo[t]>=P(t)) antes.alta(t,w,g,lg);
        if(rev[t]>=P(t)) pend.alta(t,w,g,lg);
    }
    if(cuenta!=n) throw logic_error("cuenta red");
    cout<<n<<','<<L<<','<<entero(pico)<<','<<d.tam(0)<<','<<solos<<','<<invsolo<<','<<g<<','<<lg;
    total.escribe();antes.escribe();pend.escribe();cout<<endl;
}

struct RedM{
    DSU d; I actual=1;
    vector<I> restos,indice;
    explicit RedM(I M,const char* file):d(M+1),indice(modr,0) {
        ifstream f(file); I z;
        while(f>>z) {
            if(z<=1 || z>=modr || indice[z] || (!restos.empty() && restos.back()>=z)) throw logic_error("resto");
            restos.push_back(z); indice[z]=restos.size();
        }
        if(restos.size()!=6800 || indice[padre]!=2453) throw logic_error("padres");
    }
    void subir(I M) {
        for(I a=actual+1;a<=M;a++){
            if(a%3==2) d.une(a,(2*a-1)/3);
            if(!(a&1)) d.une(a,a>>1);
            else {
                if((a&3)==1) d.une(a,(3*a+1)/4);
                Q y=a;
                while(y&1) y=paso(y);
                if((y&3)==0) d.une(a,a>>1);
            }
        }
        actual=M;
    }
    void medir(I N,ostream* detalle,bool lista){
        if(N>actual || N<1) throw logic_error("votos");
        vector<I> veces;
        if(N<actual) {
            veces.resize(N+1);
            for(I i=1;i<=N;i++) veces[d.raiz(i)]++;
        }
        auto peso=[&](I i){return N==actual?d.tam(i):veces[i];};
        I g=g_mas(N),lg=g_log(N);
        Ficha total,ext,padres;
        vector<Ficha> por(restos.size()+1);
        U cuenta=0;
        for(I m=1;m<=N;m++){
            if(lista) cout<<"id,"<<m<<','<<d.raiz(m)<<'\n';
            I w=peso(m); if(!w) continue;
            total.alta(m,w,g,lg); cuenta+=w;
            if(m!=1) ext.alta(m,w,g,lg);
            auto j=indice[m%modr];
            if(j) { padres.alta(m,w,g,lg); por[j].alta(m,w,g,lg); }
        }
        if(cuenta!=N) throw logic_error("cuenta techo");
        I act=0,actg=0;
        for(I i=1;i<por.size();i++) {
            const auto &r=por[i];
            act+=r.n>0;actg+=r.grandes>0;
            if(detalle) {
                *detalle<<N<<','<<actual<<','<<i<<','<<restos[i-1]<<','<<r.n<<','<<r.votos<<','<<r.mayor
                    <<','<<r.minmayor<<','<<r.grandes<<','<<r.vgrandes<<','<<r.vlog<<','<<r.med<<'\n';
            }
        }
        I propios=0,en_uno=0,mismos=0;
        for(I y=padre;y<=N;y+=modr) {propios++;I z=d.raiz(y); en_uno+=z==1; mismos+=z%modr==padre;}
        cout<<N<<','<<actual<<','<<g<<','<<lg<<','<<peso(1)<<','<<act<<','<<actg<<','<<propios<<','<<en_uno<<','<<mismos;
        total.escribe();ext.escribe();padres.escribe();por[2453].escribe();cout<<endl;
    }
};
int main(int argc,char**argv) {
    if (argc<2) return 2;
    string mode=argv[1];
    if(mode=="G" || mode=="g") {
        if(argc<4) return 2;
        cout<<"N,L,pico,base,pend_directos,pend_inversa,g,lg";
        Ficha::cab("todas");Ficha::cab("sin_descenso");Ficha::cab("pend");cout<<endl;
        for(int i=3;i<argc;i++){
            I n=stoul(argv[i]); if(!n || n>(1u<<28)) return 2;
            graf(n,stoul(argv[2]),mode=="g");
        }
    } else if(mode=="M" || mode=="m") {
        if(argc<5) return 2;
        I maxM=0;
        vector<pair<I,I>> casos;
        for(int i=4;i<argc;i++){
            istringstream in(argv[i]);
            I M,N; char ch;
            if(!(in>>M>>ch>>N) || ch!='/' || !N || M<N || M<maxM || M>(1u<<29)) return 2;
            maxM=M;casos.emplace_back(M,N);
        }
        RedM r(maxM,argv[2]);
        ofstream detalle;
        if(string(argv[3])!="-") {
            detalle.open(argv[3]); if(!detalle) throw logic_error("crear tabla");
            detalle<<"N,M,indice,resto,comp,votos,max,min_de_max,comp_g,votos_g,votos_log,votos_ge2\n";
        }
        cout<<"N,M,g,lg,base,activos,activos_g,origenes2453,base2453,etiqueta2453";
        for(string a:{"todas","ext","padres","piloto"}) Ficha::cab(a);
        cout<<endl;
        for(auto [M,N]:casos) {
            r.subir(M);r.medir(N,detalle.is_open()?&detalle:nullptr,mode=="m");
        }
        if(detalle.is_open() && !detalle.flush()) throw logic_error("escribir tabla");
    } else return 2;
}
