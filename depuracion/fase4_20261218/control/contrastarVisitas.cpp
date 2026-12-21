// Contraste por bloques pares y un paso impar. Se exploran todas las
// preimágenes admisibles, incluso las que habían pasado por el origen.
#define CIERRE_COMO_BIBLIOTECA
#include "cierreAltura.cpp"
#include <sstream>

struct Camino {
    A valor;
    int w=0;
    void paso() {
        int b=int(valor&1);
        w+=b;
        valor=(valor>>1)+(b ? valor+1 : 0);
    }
};
struct Visita {
    N x,t;
    int j,w;
    int libre=-1,binaria=-1,mixta=-1;
    A maximo[50];
    void preparar() {
        assert(x<(N(1)<<49));
        A z=x;
        for (int i=0;i<=49;++i) {
            maximo[i]=z>>i;
            if (i<49) z*=3;
        }
    }
    void impares(A z,int k,int d,int v) {
        // El último paso inverso de una primera bajada tiene que ser impar.
        if (z<x) {
            if (libre<0) libre=j;
            if (v<=w+16 && mixta<0) mixta=j;
            if (v<=w+2 && binaria<0) binaria=j;
            assert(w-v<(j==d ? 1 : suelo(j-d)+1));
            return;
        }
        if (binaria>=0 || z%3==0) return;
        int r=z%3==1 ? 1 : 0;
        z<<=r;
        for (int h=r+1; h<=k && z<maximo[k-h+1]; h+=2,z*=4) {
            assert(z%3==2);
            impares((z*2)/3,k-h,d+h,v+1);
            if (binaria>=0) return;
        }
    }
    // En cada destino de la columna la ruta concreta se verifica
    // en el primer representante del nivel ternario que necesita.
    bool anterior(A z,int d,int p,int b,int g) {
        int a=max(0,p-w-2-g);
        int faltan=w+2+g+b-p;
        if (a>b || d>16+suelo_dos(2+b)) return false;
        if (w+g-p < (d==16 ? 1 : suelo(16-d)+1) && z<x) {
            A paso=(A(1)<<d)*tres[w+2+g+a-p];
            A q=t/tres[a];
            A incremento=paso*q;
            assert(z>incremento);
            if (z-incremento < x-589824*tres[a]*q) return true;
        }
        if (!faltan || z%3==0 || z>=maximo[faltan]) return false;
        int r=z%3==2 ? 1 : 2;
        int maximo_d=16+suelo_dos(2+b)-faltan+1;
        for (int l=d+r;l<=maximo_d;l+=2) {
            A y=(z<<(l-d))/3;
            if (anterior(y,l,p+1,b,g)) return true;
        }
        return false;
    }
    static int suelo_dos(int i) { return 63-__builtin_clzll(tres[i]); }
};

int main(int argc,char** argv) {
    assert(argc==5);
    ifstream entrada(argv[1]),aristas(argv[2]);
    int k=stoi(argv[3]),hilos=stoi(argv[4]);
    assert(k>0 && k<=49 && 1<=hilos && hilos<=12);
    string s;
    int n;
    aristas>>n;
    assert(n==92);
    array<array<int,2>,92> vecino;
    for (auto& a:vecino) {
        int p,q,d;
        aristas>>p>>q>>d>>a[0]>>a[1];
        assert(aristas);
    }
    tres[0]=1;
    for (int i=1;i<20;++i) tres[i]=3*tres[i-1];
    auto pruebas=estados(K);
    vector<pair<N,N>> datos;
    getline(entrada,s);
    while (getline(entrada,s)) {
        auto i=s.find(',');
        N r=stoull(s.substr(0,i)),t=stoull(s.substr(i+1));
        datos.emplace_back(r,t);
    }
    vector<string> salidas(datos.size());
    #pragma omp parallel for num_threads(hilos) schedule(dynamic)
    for (int idx=0;idx<int(datos.size());++idx) {
        auto [r,t]=datos[idx];
        N x=r+589824*t;
        Visita v{};
        v.x=x;
        v.t=t;
        v.preparar();
        Camino a{x};
        int m=0,p=0,id=0,altura=-1,encuentro=-1;
        bool columna=false;
        for (int j=0;j<=H;++j) {
            if (v.binaria<0) {
                v.j=j;
                v.w=a.w;
                v.impares(a.valor,k,0,0);
            }
            if (j==16) {
                v.w=a.w;
                id=v.w==16 ? 2 : 0;
                columna=v.anterior(a.valor,0,0,id ? 14 : 12,0);
                if (id && !columna) columna=v.anterior(3*a.valor+2,0,0,14,1);
            }
            if (j>=16 && j<H) {
                int b=a.valor%2;
                if (j<J) {
                    id=vecino[id][b];
                    if (id==1 && encuentro<0) encuentro=j+1;
                }
                if (altura<0) {
                    int z=a.valor%M;
                    auto u=bordes(j,pruebas[z]);
                    bool exige=p || a.w==suelo(j)+1;
                    p=exige && z%3==2;
                    if (a.w<=u.corte) altura=j+1;
                    if (b) {
                        if (a.w<=u.uno || m==4) altura=j+1;
                        m=u.avisos(a.w)|(m<3 ? m : 0);
                        if (m==3) altura=j+1;
                    } else {
                        if (a.w<=suelo(j+1) || (exige && !p) || m==3) altura=j+1;
                        m=m==1 ? 3 : m==2 ? 4 : 0;
                    }
                }
            }
            if (j<H) a.paso();
        }
        if (altura<0 && !prolongar(pruebas,H,a.w,a.valor%M,p,m,false)) altura=H+1;
        ostringstream fila;
        fila<<r<<','<<t<<','<<altura<<','<<encuentro<<','<<v.libre<<','<<v.binaria
            <<','<<v.mixta<<','<<columna<<'\n';
        salidas[idx]=fila.str();
    }
    cout<<"padre,t,altura,vecino,j,j0,j14,columna\n";
    for (auto& fila:salidas) cout<<fila;
}
