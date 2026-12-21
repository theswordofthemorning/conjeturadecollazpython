// Excluir por máscaras los intervalos entre candidatos de signo consecutivos.
#define EXPORTAR_MINIMOS
#include "contrastarGiro.cpp"

void verificar(N r,const vector<N>& v) {
    assert(v.size()>=2&&v.back()<(N(1)<<35));
    for(N t:v)assert(control(r,t,FIN)==FIN+1);
    N desde=v.front()+1,hasta=v.back();
    for(N b=0;b<BAJOS;++b) {
        N z=r+589824*b;
        int w=0;
        for(int i=0;i<INICIO;++i) {
            w+=z&1;
            z=(z>>1)+(z&1)*(z+1);
        }
        if(w<peso[INICIO] || control(r,b,INICIO)<=INICIO)continue;
        N m=tres[w+2];
        for(N q=desde/BAJOS;b+q*BAJOS<hasta;q+=64) {
            A x=z+A(m)*q;
            N mascara=ventana[w][x%TAM];
            while(mascara) {
                int a=__builtin_ctzll(mascara);
                mascara&=mascara-1;
                N t=b+(q+a)*BAJOS;
                if(t>=hasta)break;
                if(t<desde||!pendiente(x+m*a,w,FIN))continue;
                if(control(r,t,FIN)>FIN)
                    assert(binary_search(v.begin(),v.end(),t));
            }
        }
    }
}

int main(int argc,char**argv){
    assert(argc==4);
    tablas(argv[1]);
    int hilos=stoi(argv[3]);
    assert(1<=hilos&&hilos<=8);
    ifstream f(argv[2]);
    map<N,vector<N>> visitas;
    N r,t;
    while(f>>r>>t) {
        auto& v=visitas[r];
        assert(v.empty()||t>v.back());
        v.push_back(t);
    }
    assert(f.eof()&&!visitas.empty());
    vector<N> padres;
    N total=0;
    for(auto& [s,v]:visitas) {
        padres.push_back(s);
        total+=v.back()-v.front();
    }
    #pragma omp parallel for schedule(dynamic,1) num_threads(hilos)
    for(int i=0;i<int(padres.size());++i) {
        N s=padres[i];
        verificar(s,visitas.at(s));
    }
    cout<<"Padres "<<padres.size()<<", longitud adicional "<<total<<'\n';
}
