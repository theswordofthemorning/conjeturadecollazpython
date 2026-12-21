// Primer paso de la criba F4-59 al sobrepasar un t ya conocido.
// El índice para cada uno de los once tipos se guarda durante todas las rondas.
#define EXPORTAR_MINIMOS
#include "minimosGiro.cpp"

N siguiente(Padre p,N primer,N tope,const vector<Prefijo>& v) {
    N inv=1;
    for(int i=0;i<5;i++)inv*=2-p.factor*inv;
    N giro0=p.z*inv%M;
    assert(giro0*p.factor%M==p.z%M);
    N z=primer+giro0;
    auto it=lower_bound(v.begin(),v.end(),z%M,
                        [](const Prefijo& a,N b){return (a.u>>5)<b;});
    for(N i=z/M*M;i<tope+giro0;i+=M,it=v.begin()) {
        for(;it!=v.end();++it) {
            N t=i+(it->u>>5)-giro0;
            if(t>=tope)return tope;
            assert(t>=primer);
            int h=it->u%32;
            N alto=(p.z+p.factor*t)>>D;
            A x=A(alto)*tres[h]+it->efecto;
            if(!posible(x,p.w+h,(LIMITE-16-D)/L))continue;
            if(exacto(p.r,t,LIMITE)>LIMITE)return t;
        }
    }
    return tope;
}

int main(int argc,char** argv) {
    assert(argc==3);
    int bits=stoi(argv[1]),hilos=stoi(argv[2]);
    assert(bits>1&&bits<=35&&hilos>0&&hilos<=8);
    preparar();
    map<pair<int,int>,vector<Prefijo>> listas;
    int n;
    while(cin>>n) {
        if(!n)return 0;
        assert(n>=1&&n<=6800);
        vector<Padre> padres(n);
        vector<N> minimo(n),salida(n);
        vector<const vector<Prefijo>*> v(n);
        for(int i=0;i<n;++i) {
            N r;
            cin>>r>>minimo[i];
            assert(cin&&minimo[i]<(N(1)<<bits));
            auto p=iniciar(r);
            auto k=make_pair(p.w,p.a);
            if(!listas.count(k))listas[k]=giro(p.w,p.a);
            padres[i]=p;
            v[i]=&listas[k];
        }
        #pragma omp parallel for schedule(dynamic,1) num_threads(hilos)
        for(int i=0;i<n;++i)
            salida[i]=siguiente(padres[i],minimo[i],N(1)<<bits,*v[i]);
        for(int i=0;i<n;++i)cout<<padres[i].r<<' '<<salida[i]<<'\n';
        cout.flush();
    }
    assert(cin.eof());
}
