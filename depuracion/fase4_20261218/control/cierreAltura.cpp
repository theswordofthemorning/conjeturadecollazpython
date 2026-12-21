// Prolongación de F4-158. Busca un camino hasta una zona donde
// el margen permite toda sucesión que no pierda altura relativa.
#define ALTURA_COMO_BIBLIOTECA
#include "alturaVecino.cpp"
#include <fstream>
#include <map>
#include <set>

constexpr int K=10, H=389, TOPE=258, J=68;
constexpr int M=59049;

// En la prueba corta se admiten tres bits y luego sólo se mira el
// control directo y el conflicto entre el signo y la salida prohibida.
// En la larga se exige alcanzar el margen con los avisos ya vacíos.
int prolongar(const vector<Prueba>& t,int j,int w,int z,int p,int modo,bool corta) {
    auto b=bordes(j,t[z]);
    if (w<=b.corte || (p && z%3==2 && modo==2)) return 0;
    if (corta && j==H+3) return j;
    bool holgado=w>=suelo(j)+14;
    if (holgado && !p && !modo) return j;
    if (j==429) return 0;

    bool exige=p || w==suelo(j)+1;
    int pos=exige && z%3==2;
    int avisos=b.avisos(w)|(modo<3 ? modo : 0);
    for (int i=0;i<2;++i) {
        bool bit=holgado ? i : !i;
        int final=0;
        if (bit && w>b.uno && modo!=4 && avisos!=3)
            final=prolongar(t,j+1,w+1,t[z].impar,pos,avisos,corta);
        if (!bit && w>suelo(j+1) && (!exige || pos) && modo!=3) {
            int nuevo=modo==1 ? 3 : modo==2 ? 4 : 0;
            final=prolongar(t,j+1,w,t[z].par,pos,nuevo,corta);
        }
        if (final) return final;
    }
    return 0;
}

void preparar(vector<Fila>& filas,const vector<Prueba>& t,const char* salida) {
    ofstream tabla(salida);
    tabla<<"indicador,admisibles,cerrados,fecha_maxima\n";
    vector<array<int,3>> tipos(10);
    for (int w=suelo(H)+1;w<=TOPE;++w) {
        filas[w].resize(2*M/3);
        for (int z=1;z<M;++z) if (z%3)
            for (int m=0;m<5;++m) for (int p=0;p<2;++p) {
                int a=prolongar(t,H,w,z,p,m,true);
                int b=prolongar(t,H,w,z,p,m,false);
                assert(bool(a)==bool(b));
                auto& v=tipos[m*2+p];
                ++v[!a];
                v[2]=max(v[2],b);
                if (b) filas[w][indice(z)][p][m].v[0]=1;
            }
    }
    for (int f=0;f<10;++f) {
        auto [a,b,h]=tipos[f];
        assert(a+b==511758);
        tabla<<f<<','<<a<<','<<b<<','<<h<<'\n';
    }
    assert(tabla);
}

struct Descuento {
    int coincidencias=0;
    int antes=0;
    Entero nuevas;
    vector<Clave> marcas;
};

// Las palabras son disjuntas por su representante módulo 2^34.
// Si el vecino ya se reunió, el prefijo no se vuelve a contar.
void trazar(const vector<Prueba>& t,const vector<array<int,2>>& tabla,
            const char* ruta,map<int,Descuento>& historial,Cuenta& vecinos) {
    ifstream f(ruta);
    N x,y;
    set<N> leidos;
    while (f>>x>>y) {
        assert(x<(N(1)<<34) && y>0 && y<x && leidos.insert(x).second);
        int r=x%65536;
        Descuento& fila=historial[r];
        ++fila.coincidencias;
        int w=0,v=0,m=0,p=0,id=r==65535 ? 2 : 0;
        for (int j=0;j<34;++j) {
            int bit=x%2;
            if (j>=16) {
                auto b=bordes(j,t[x%M]);
                assert(w>b.corte);
                bool exige=p || w==suelo(j)+1;
                p=exige && x%3==2;
                if (bit) {
                    assert(w>b.uno && m!=4);
                    m=b.avisos(w)|(m<3 ? m : 0);
                    assert(m!=3);
                } else {
                    assert(w>suelo(j+1) && (!exige || p) && m!=3);
                    m=m==1 ? 3 : m==2 ? 4 : 0;
                }
                id=tabla[id][bit];
            }
            w+=bit;
            v+=y%2;
            x=bit ? (3*x+1)/2 : x/2;
            y=y%2 ? (3*y+1)/2 : y/2;
        }
        assert(x==y && w==v);
        Clave estado={w,int(x%M),id,p,m};
        if (id==1) ++fila.antes;
        else if (r==65535) ++vecinos[estado.valor(M)];
        else fila.marcas.push_back(estado);
    }
    assert(f.eof() && leidos.size()==433896);
}

#ifndef CIERRE_COMO_BIBLIOTECA
int main(int argc,char** argv) {
    assert(argc==7);
    int hilos=stoi(argv[1]);
    assert(hilos>=1 && hilos<=12);
    tres[0]=1;
    for (int j=1;j<20;++j) tres[j]=3*tres[j-1];
    ifstream aristas(argv[2]);
    int n=0;
    aristas>>n;
    assert(n==92);
    vector<array<int,2>> tabla(n);
    for (auto& a:tabla) {
        int p,q,d;
        aristas>>p>>q>>d>>a[0]>>a[1];
        assert(aristas && a[0]>=0 && a[0]<n && a[1]>=0 && a[1]<n);
    }
    ifstream origenes(argv[3]);
    set<int> bajos;
    int x,a,b,c,d;
    int cantidad=0;
    while (origenes>>x>>a>>b>>c>>d) {
        bajos.insert(x%65536);
        ++cantidad;
    }
    assert(cantidad==6800 && bajos.size()==1360);

    auto t=estados(K);
    vector<Fila> filas(H+2);
    preparar(filas,t,argv[4]);
    cerr<<"Clasificación de los extremos terminada\n";
    retrocede(filas,t,H,TOPE,J,hilos,true);
    Entero conVecino;
    for (auto [codigo,v]:prefijos(t,tabla,J)) {
        auto [w,z,id,p,m]=Clave::leer(codigo,M);
        assert(id==0 && w<=TOPE);
        conVecino.agrega(filas[w][indice(z)][p][m],v);
    }
    cerr<<"Resuelta la fila del vecino\n";
    map<int,Descuento> historial;
    Cuenta vecinos;
    trazar(t,tabla,argv[5],historial,vecinos);
    for (auto [codigo,v]:prolongar_prefijos(t,tabla,J,move(vecinos),34)) {
        auto [w,z,id,p,m]=Clave::leer(codigo,M);
        assert(id==0);
        historial[65535].nuevas.agrega(filas[w][indice(z)][p][m],v);
    }
    retrocede(filas,t,J,TOPE,34,hilos,true);
    ofstream descuento(argv[6]);
    descuento<<"binario,coincidencias,previas34,nuevas\n";
    for (auto& [r,h]:historial) {
        assert(bajos.count(r));
        for (const auto& e:h.marcas)
            h.nuevas.agrega(filas[e.w][indice(e.z)][e.p][e.m],1);
        descuento<<r<<','<<h.coincidencias<<','<<h.antes<<','<<h.nuevas.texto()<<'\n';
    }
    assert(descuento);
    retrocede(filas,t,34,TOPE,16,hilos,true);
    cout<<"binario,peso,resto,restantes\n";
    for (int r:bajos) {
        int y=r,w=0;
        for (int j=0;j<16;++j) {
            w+=y%2;
            y=y%2 ? (3*y+1)/2 : y/2;
        }
        assert(11<=w && w<=16 && y%3 && (w==16)==(r==65535));
        int z=y%M;
        const auto& respuesta=w==16 ? conVecino : filas[w][indice(z)][0][0];
        cout<<r<<','<<w<<','<<z<<','<<respuesta.texto()<<'\n';
    }
}
#endif
