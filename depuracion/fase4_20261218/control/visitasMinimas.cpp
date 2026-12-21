// Primer destino con socio de reloj acotado. El origen es cada mínimo a 389.
// Se distinguen la visita literal y dos niveles de elevación a progresiones.
#define CIERRE_COMO_BIBLIOTECA
#include "cotejarCierre.cpp"
#include <sstream>
using Grande = unsigned __int128;
constexpr int MAXIMO = 92;
struct Registro {
    int j=-1,d=-1,p=-1;
    N y=0;
};
struct Origen {
    int padre;
    N parametro, x;
    vector<Grande> ruta;
    vector<int> pesos;
    int altura=-1,vecino=-1,pares=0,escalones=0;
    Registro libre,binaria,mixta;
    N nodos=0;
    Grande limite[MAXIMO+1];
    Origen(int r,N t,N n): padre(r), parametro(t), x(n) {
        assert(x==padre+589824*t && t<(1u<<31));
        ruta.push_back(n);
        pesos.push_back(0);
        for (int j=0;j<H;++j) {
            Grande z=ruta.back();
            assert(z<(Grande(1)<<100));
            pesos.push_back(pesos.back()+int(z%2));
            ruta.push_back(z%2 ? (3*z+1)/2 : z/2);
            assert(ruta.back()>=n);
        }
    }
    // Las cuatro columnas de pruebas binarias de F4-222. El signo se
    // cumple por elección del dato. Las pruebas se permiten solapar.
    void clasificar(const Tabla& tabla) {
        int f=0,n=pesos[16]==16 ? 2 : 0;
        for (int j=16;j<H;++j) {
            int b=ruta[j]%2,z=ruta[j]%tabla.M;
            if (j<J) {
                n=tabla.vecinos[n][b];
                if (n==1 && vecino<0) vecino=j+1;
            }
            if (f>=0) {
                f=tabla.sucesor(j,pesos[j],z,f,b);
                if (f<0) altura=j+1;
            }
        }
        if (f>=0) {
            altura=H+1;
            for (int i=0;i<8;++i)
                if (admisible(tabla,pesos[H],ruta[H]%tabla.M,f,i)) altura=-1;
        }
        assert(pesos[34]>=22);
        for (N d=1;d<(N(1)<<(34-pesos[34]));++d) {
            Grande a=x-d;
            int w=0;
            for (int j=0;j<34;++j) {
                w+=a%2;
                a=a%2 ? (3*a+1)/2 : a/2;
            }
            if (a==ruta[34] && w==pesos[34]) {pares=int(d);break;}
        }
        if (pesos[16]!=16) return;
        for (int h=1;h<=15;h+=2) {
            Grande a=x+1-(1u<<h);
            int w=0;
            for (int j=0;j<49;++j) {
                w+=a%2;
                a=a%2 ? (3*a+1)/2 : a/2;
            }
            if (a==ruta[49] && w==pesos[49]) {escalones=h;break;}
        }
    }
    // Para y<x, T^d(y)+1 <= (3/2)^d x. Se trunca la rama si ni
    // siquiera d pasos impares permiten alcanzar el sitio que se invierte.
    void buscar(int j,int d,int p,Grande a,int maxd) {
        ++nodos;
        if (a<x) {
            Registro resultado{j,d,p,N(a)};
            if (libre.j<0) libre=resultado;
            int v=pesos[j]-p;
            int i=j-d;
            // Comparación exacta 3^(w-p) <= 2^(j-d). En este intervalo
            // los pisos de i log_3 2 coinciden con los de 4961 i/7863.
            int corte=i>=0 ? 4961*i/7863 : -1-4961*(-i)/7863;
            assert(v<=corte);
            if (v>=-16 && mixta.j<0) mixta=resultado;
            if (v>=-2 && binaria.j<0) binaria=resultado;
            return;
        }
        if (binaria.j>=0 || a>=limite[maxd-d] || a%3==0) return;
        if (libre.j>=0) {
            int faltan=pesos[j]+(mixta.j<0 ? 16 : 2)-p;
            if (faltan<=0 || a>=limite[min(faltan,maxd-d)]) return;
        }
        if (a%3==2) buscar(j,d+1,p+1,(a*2-1)/3,maxd);
        buscar(j,d+1,p,a*2,maxd);
    }
    void calcular(int D) {
        Grande z=x;
        for (int i=0;i<=D;++i) {
            limite[i]=z;
            assert(limite[i]<(Grande(1)<<110));
            z=(3*z+1)/2;
        }
        buscar(0,0,0,x,D);
        for (int j=1;j<=H && binaria.j<0;++j) {
            Grande a=ruta[j];
            if (a%3!=2 || a>=limite[D]) continue;
            // Para el primer encuentro, el predecesor del visitante
            // necesariamente difiere del del origen.
            if (ruta[j-1]%2) buscar(j,1,0,2*a,D);
            else buscar(j,1,1,(2*a-1)/3,D);
        }
    }
};
int main(int argc,char** argv) {
    assert(argc==5);
    int D=stoi(argv[3]),hilos=stoi(argv[4]);
    assert(1<=D && D<=MAXIMO && 1<=hilos && hilos<=12);
    Tabla tabla;
    tabla.cargar(argv[1]);
    ifstream entrada(argv[2]);
    string linea;
    getline(entrada,linea);
    vector<Origen> filas;
    while (getline(entrada,linea)) {
        replace(linea.begin(),linea.end(),',',' ');
        istringstream f(linea);
        int r;
        N t,x;
        f>>r>>t>>x;
        assert(f && r>1);
        filas.emplace_back(r,t,x);
    }
    N nodos=0;
    #pragma omp parallel for num_threads(hilos) schedule(dynamic) reduction(+:nodos)
    for (size_t i=0;i<filas.size();++i) {
        filas[i].clasificar(tabla);
        filas[i].calcular(D);
        nodos+=filas[i].nodos;
    }
    cout<<"padre,t,altura,vecino,distancia34,exponente49,j,d,p,y,j0,d0,p0,y0,j14,d14,p14,y14\n";
    for (const auto& f: filas) {
        cout<<f.padre<<','<<f.parametro<<','<<f.altura<<','<<f.vecino<<','<<f.pares<<','<<f.escalones;
        for (auto v:{f.libre,f.binaria,f.mixta})
            cout<<','<<v.j<<','<<v.d<<','<<v.p<<','<<v.y;
        cout<<'\n';
    }
    cerr<<filas.size()<<" filas, "<<nodos<<" visitas al árbol, límite "<<D<<'\n';
}
