// Suma conjunta por tablas de dispersión hasta 68 y por retroceso
// desde los estados prolongables en 389. Un socio nuevo no permite
// olvidar si el vecino original habría retirado la misma palabra.
#define CIERRE_COMO_BIBLIOTECA
#include "cierreAltura.cpp"

constexpr int FIN=49;
constexpr N EJEMPLO=21001404415ULL;

Clave datos(N x,int j,const vector<Prueba>& t,const vector<array<int,2>>& red) {
    assert(x%65536==65535 && x<(N(1)<<j));
    int m=0,p=0,n=2,w=16;
    A u=(x/65536+1)*A(tres[16])-1;
    for (int i=16;i<j;i++) {
        int bit=u%2;
        auto b=bordes(i,t[u%M]);
        assert(w>b.corte);
        bool pide=p || w==suelo(i)+1;
        p=pide && u%3==2;
        if (bit) {
            assert(w>b.uno && m!=4);
            m=b.avisos(w)|(m<3 ? m : 0);
            assert(m!=3);
            u=3*u+1;
        } else {
            assert(w>suelo(i+1) && (!pide || p) && m!=3);
            m=m==1 ? 3 : m==2 ? 4 : 0;
        }
        w+=bit;
        u/=2;
        n=red[n][bit];
        assert(n!=1);
    }
    return {w,int(u%M),n,p,m};
}

#ifndef SOLO_DATOS_VUELTA
int main(int argc,char** argv) {
    assert(argc==5);
    int hilos=stoi(argv[1]);
    assert(1<=hilos && hilos<=12);
    tres[0]=1;
    for (int j=1;j<20;++j) tres[j]=3*tres[j-1];
    ifstream aristas(argv[2]);
    int n=0;
    aristas>>n;
    assert(n==92);
    vector<array<int,2>> red(n);
    for (auto& f:red) {
        int p,q,d;
        aristas>>p>>q>>d>>f[0]>>f[1];
        assert(aristas);
    }
    auto t=estados(K);
    using Grupo=map<int,Cuenta>;
    map<int,Grupo> lote;
    map<int,N> inicio;
    ifstream f(argv[3]);
    N c;
    while (f>>c) {
        N x=c>>10;
        int j=34+int(c/32%32),e=c%32;
        assert(35<=j && j<=FIN && 0<e && e<=15 && e%2);
        if (x==EJEMPLO && j==35) {assert(e==1); e=0;}
        ++lote[e][j][datos(x,j,t,red).valor(M)];
        ++inicio[e];
    }
    assert(f.eof() && inicio[0]==1);
    // A la misma fecha se unen las multiplicidades de los prefijos
    // retirados antes y los que se acaban de retirar.
    map<int,Cuenta> fin;
    for (auto& [e,grupos]:lote) {
        Cuenta capa;
        for (int j=35;j<J;j++) {
            auto& nuevos=grupos[j];
            if (capa.empty()) capa.swap(nuevos);
            else for (const auto& [k,v]:nuevos) capa[k]+=v;
            Cuenta().swap(nuevos);
            if (!capa.empty()) capa=prolongar_prefijos(t,red,j+1,move(capa),j,j+1==J);
        }
        fin[e].swap(capa);
        cerr<<"Exponente "<<e<<" en 68, estados "<<fin[e].size()<<'\n';
    }

    vector<Fila> filas(H+2);
    preparar(filas,t,argv[4]);
    retrocede(filas,t,H,TOPE,J,hilos,true);
    cout<<"e,prefijos,clases68,ganadas\n";
    for (auto& [e,cuenta]:fin) {
        N peso=0;
        Entero nuevas;
        for (auto [codigo,v]:cuenta) {
            auto [w,z,id,p,m]=Clave::leer(codigo,M);
            assert(id==0 && w<=J);
            peso+=v;
            nuevas.agrega(filas[w][indice(z)][p][m],v);
        }
        assert(peso<=(N(1)<<(J-16)));
        cout<<e<<','<<inicio[e]<<','<<peso<<','<<nuevas.texto()<<'\n';
    }
}
#endif
