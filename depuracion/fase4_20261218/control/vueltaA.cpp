// Reencuentros por inversión de las ecuaciones qY=pX+d. Se agrupa por
// el estado del par en 34. No se leen las 2^33 extensiones una por una.
#define CIERRE_COMO_BIBLIOTECA
#include "iguales34.cpp"
#include <unordered_set>

using I=int64_t;
constexpr int LARGO=15, NIVELES=2*LARGO+1;
struct Inicio { N x,z; int w,m,p,antiguo,e; };
array<unordered_map<I,vector<Inicio>>,NIVELES> origenes;
vector<array<int,2>> red;
vector<N> aciertos;
array<N, LARGO+1> caminos{},usados{};
array<N, 35> inv{};
array<vector<N>, LARGO+1> palabra;
int tope;

void precalcular() {
    construir();
    for (int i=0;i<=34;i++) {
        N u=1;
        for (int j=0;j<4;j++) u*=2-potencia[i]*u; // inverso módulo 2^16
        assert(((u*potencia[i]) & 65535)==1);
        inv[i]=u;
    }
    for (int n=1;n<=tope;n++) {
        palabra[n].resize(1<<n);
        for (int i=0;i<(1<<n);i++) {
            Sitio x(i);
            int b=0;
            for (int j=0;j<n;j++) {
                b=2*b+x.valor%2;
                x.avanzar();
            }
            palabra[n][b]=i;
        }
    }
}

// El modo y el signo se conservan junto al estado del vecino antiguo.
bool pasar(int j,int i,int& w,int& z,int& m,int& p,int& n) {
    auto b=bordes(j,g[z]);
    if (w<=b.corte) return false;
    bool exige=p || w==suelo(j)+1;
    p=exige && z%3==2;
    if (i) {
        if (m==4) return false;
        m=b.avisos(w)|(m<3 ? m : 0);
        if (m==3 || w<=b.uno) return false;
        z=g[z].impar;
        ++w;
    } else {
        if (m==3 || w<=suelo(j+1) || (exige && !p)) return false;
        m=m==1 ? 3 : m==2 ? 4 : 0;
        z=g[z].par;
    }
    n=red[n][i];
    return true;
}

void entradas() {
    int leidos=0,iguales=0,anteriores=0,libres=0;
    for (N x=65535;x<(N(1)<<34);x+=65536) {
        int w=16,z=M-1,m=0,p=0,n=2;
        Sitio u(x);
        for (int j=0;j<16;j++) u.avanzar();
        int j=16;
        for (;j<34;j++) {
            int i=u.valor%2;
            // Se conservan también los ya retirados por la tabla
            // para cotejar el perfil de F4-218 antes de restarlos.
            if (!pasar(j,i,w,z,m,p,n)) break;
            u.avanzar();
        }
        if (j!=34) continue;
        assert(w==u.w && z==int(u.valor%M));
        ++leidos;
        if (n==1) ++anteriores;
        N y=menor(w,u.valor);
        assert(0<y && y<=x);
        if (y<x) { ++iguales; continue; }
        assert(n!=1);
        ++libres;
        for (int e=1;e<=15;e+=2) {
            Sitio v(x+1-(1<<e));
            for (int i=0;i<34;i++) v.avanzar();
            int a=v.w-w;
            if (abs(a)>tope) continue;
            // Ambos términos son menores que 3^max(w,v.w).
            I d=I(v.valor*potencia[max(-a,0)])-I(u.valor*potencia[max(a,0)]);
            origenes[a+LARGO][d].push_back({x,u.valor,w,m,p,n,e});
        }
    }
    assert(leidos==242164 && iguales==128567 && libres==113597 && anteriores==128424);
    cerr<<"Entradas en 34 "<<leidos<<", descartadas "<<iguales
        <<", tabla antes de la frontera "<<anteriores<<"\n";
}

// Se antepone un par de paridades. Las últimas tienen que diferir.
// La palabra acumulada guarda primero el bit de X que se lee en 34.
void invertir(int l,int a,I d,N bits) {
    ++caminos[l];
    auto& grupo=origenes[LARGO+a];
    auto punto=grupo.find(d);
    if (punto!=grupo.end()) {
        ++usados[l];
        for (const Inicio& r:punto->second) {
            int w=r.w,z=r.z%M,m=r.m,p=r.p,n=r.antiguo;
            int t=l-1;
            for (;t>=0;--t) {
                int i=(bits>>t)&1;
                if (!pasar(34+l-1-t,i,w,z,m,p,n) || n==1) break;
            }
            if (t>=0) continue;
            assert(l>0 && (r.e!=1 || n==0));
            N u=((palabra[l][bits]-r.z)*inv[r.w])&((1<<l)-1);
            N x=r.x+(u<<34);
            aciertos.push_back((x<<10)+32*l+r.e);
        }
    }
    if (l==tope) return;
    for (int i:{0,1}) for (int j:{0,1}) {
        if (l==0 && i==j) continue;
        int b=a+i-j;
        I v=2*d+I(potencia[max(0,a)])*i-I(potencia[max(0,-a)])*j;
        I u=potencia[i+max(0,a)-max(0,b)];
        if (v%u==0) invertir(l+1,b,v/u,bits+(i<<l));
    }
}

int main(int argc,char** argv) {
    assert(argc==3);
    tope=stoi(argv[1]);
    assert(1<=tope && tope<=LARGO);
    ifstream f(argv[2]);
    int n;
    f>>n;
    assert(f && n==92);
    red.resize(n);
    for (auto& v:red) {
        int p,q,d;
        f>>p>>q>>d>>v[0]>>v[1];
        assert(f);
    }
    precalcular();
    entradas();
    invertir(0,0,0,0);
    for (int l=1;l<=tope;l++)
        cerr<<l<<' '<<caminos[l]<<' '<<usados[l]<<'\n';
    // Los bits de menor índice van primero en el árbol. Un intervalo
    // que empieza en el mismo punto se atiende por longitud y después e.
    vector<pair<N,N>> claves;
    for (N n:aciertos) {
        N rev=0,x=n>>26;
        for (int j=0;j<18+tope;j++) {
            rev=2*rev+(x&1);
            x>>=1;
        }
        claves.emplace_back(rev,n);
    }
    sort(claves.begin(),claves.end());
    aciertos.clear();
    N fin=0;
    for (auto [i,c]:claves) {
        if (i<fin) continue;
        int l=(c/32)%32;
        fin=i+(N(1)<<(tope-l));
        aciertos.push_back(c);
    }
    sort(aciertos.begin(),aciertos.end());
    for (N n:aciertos) cout<<n<<'\n';
}
