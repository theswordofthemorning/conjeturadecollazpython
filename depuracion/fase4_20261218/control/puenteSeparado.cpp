// Contraste por sumas y restas separadas. Propagar desde 16 la tabla
// de 90 estados sin el aviso previo, restar las retiradas de 34 y
// 35 a 49, por último trasladar los dos extremos descritos en F4-229.
#define SOLO_DATOS_VUELTA
#include "saldoVueltaA.cpp"

int main(int argc,char** argv) {
    assert(argc==4);
    tres[0]=1;
    for(int i=1;i<20;++i)tres[i]=3*tres[i-1];
    ifstream aristas(argv[1]);
    int n;
    aristas>>n;
    assert(n==92);
    vector<array<int,2>> red(n);
    for(auto& v:red) {
        int a,b,c;
        aristas>>a>>b>>c>>v[0]>>v[1];
        assert(aristas);
    }
    auto tabla=estados(K);
    map<array<int,3>,int64_t> cuentas;
    auto poner=[&](Cuenta capa,int signo) {
        for(auto [a,v]:capa) {
            auto [w,z,i,p,m]=Clave::leer(a,M);
            assert(!i);
            assert(!m || (m<=2)==(z%3==2));
            int grupo=p|(m?1+(m-1)%2:0);
            if(grupo!=3)cuentas[{w,z,grupo}]+=signo*int64_t(v);
        }
    };
    poner(prefijos(tabla,red,J),1);
    Cuenta pares;
    {
        map<int,Descuento> previos;
        trazar(tabla,red,argv[2],previos,pares);
    }
    poner(prolongar_prefijos(tabla,red,J,move(pares),34),-1);
    ifstream descartar(argv[3]);
    array<Cuenta,50> retirados;
    N c,total=0;
    while(descartar>>c) {
        int j=34+(c/32)%32;
        ++retirados[j][datos(c/1024,j,tabla,red).valor(M)];
        ++total;
    }
    assert(descartar.eof() && total==5162173);
    Cuenta capa;
    for(int j=35;j<=49;++j) {
        for(auto [llave,v]:retirados[j])capa[llave]+=v;
        Cuenta().swap(retirados[j]);
        capa=prolongar_prefijos(tabla,red,j+1,move(capa),j,false);
    }
    poner(prolongar_prefijos(tabla,red,J,move(capa),50),-1);
    int t=1;
    for(int j=0;j<67;++j)t=3*t%M;
    int z=(t-1+M)%M;
    z=(z+(z%2)*M)/2;
    for(auto [w,r]:{array<int,2>{67,z},array<int,2>{68,M-1}}) {
        cuentas[{w,r,0}]--;
        cuentas[{w,r,1}]++;
    }
    for(auto [clave,v]:cuentas) {
        assert(v>=0);
        if(v)cout<<clave[0]<<' '<<clave[1]<<' '<<clave[2]<<' '<<v<<'\n';
    }
}
