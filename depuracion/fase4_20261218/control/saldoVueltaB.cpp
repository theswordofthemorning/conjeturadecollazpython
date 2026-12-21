// Ordenación de palabras y aritmética de 32 bits. La clasificación
// independiente de la frontera procede del segundo control de F4-218.
#define CIERRE_COMO_BIBLIOTECA
#include "cotejarCierre.cpp"

Lista extremo(const Tabla& tabla, N x,int h) {
    int w=0,n=2,f=0;
    __uint128_t y=x;
    for (int j=0;j<h;j++) {
        int b=y&1;
        if (j>=16) {
            f=tabla.sucesor(j,w,y%tabla.M,f,b);
            n=tabla.vecinos[n][b];
            assert(f>=0 && n!=1);
        }
        y=(y>>1)+b*(y+1);
        w+=b;
    }
    return {w,int(y%tabla.M),f,n,1};
}

int main(int argc,char** argv) {
    assert(argc==4);
    int hilos=stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    Tabla t;
    t.cargar(argv[2]);
    assert(t.k==10);
    ifstream f(argv[3]);
    map<int,array<vector<Lista>,50>> orig;
    map<int,N> cuenta;
    N c;
    while (f>>c) {
        N x=c/1024;
        int h=34+(c%1024)/32;
        int e=c%32;
        assert(h>=35 && h<=49 && e%2==1 && e<=15);
        if (h==35 && x==21001404415ULL) {
            assert(e==1);
            e=0;
        }
        orig[e][h].push_back(extremo(t,x,h));
        ++cuenta[e];
    }
    assert(f.eof() && cuenta[0]==1);
    map<int, vector<Lista>> saldo;
    for (auto& [e,grupo]:orig) {
        vector<Lista> capa;
        for (int j=35;j<=49;++j) {
            auto& altas=grupo[j];
            capa.insert(capa.end(),altas.begin(),altas.end());
            vector<Lista>().swap(altas);
            if (!capa.empty()) capa=tramos(t,j+1,move(capa),j,false);
        }
        saldo[e]=tramos(t,J,move(capa),50);
        cerr<<"Exponente "<<e<<" en 68, estados "<<saldo[e].size()<<'\n';
    }
    vector<Nivel> filas(TOPE+1);
    frontera(t,filas,hilos);
    retroceso(t,filas,H-1,J,hilos);
    cout<<"e,prefijos,clases68,ganadas\n";
    for (auto& [e,nodos]:saldo) {
        N abiertos=0;
        Contador total;
        for (auto [w,z,s,n,v]:nodos) {
            assert(!n);
            acumular(total,filas[w][iresto(z)][s],v);
            abiertos+=v;
        }
        cout<<e<<','<<cuenta[e]<<','<<abiertos<<','<<total.decimal()<<'\n';
    }
}
