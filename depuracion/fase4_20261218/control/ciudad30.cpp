// Una rama por padre, antes de poner el signo de la criba en el paso 30.
// Las dos compilaciones recuperan la misma restricción por rutas distintas.
#ifdef PLANTILLAS
#include "marcas30.hpp"
#else
#include "contrastar30.hpp"
#endif

int main(int argc, char **argv) {
    if (argc!=2) return 1;
    ifstream f(argv[1]);
    for (int j=1;j<int(size(pot));++j) pot[j]=3*pot[j-1];
#ifdef PLANTILLAS
    precision=7;
    Formas formas;
#endif
#ifdef UNOS
    cout<<"r,peso,t14,w30,c30,m0,m1\n";
#else
    cout<<"r,peso,d,t14,w30,c30,m0,m1\n";
#endif
    for (int i=0;i<6800;++i) {
#ifdef PLANTILLAS
        int r,l;
        f>>r>>l;
        Bolsas bolsa;
        bolsa.iniciar(f,7);
        Consulta visita(formas,bolsa);
        N x=r;
        int w=0;
        for (int j=0;j<16;++j) {
            w+=x%2;
            x=(x%2 ? 3*x+1 : x)/2;
        }
#ifdef UNOS
        constexpr int meta=1;
#else
        int d=0;
        while (pot[w]>=(N(1)<<(18+d))) ++d;
        const int meta=5<<d;
#endif
        int t=0;
        for (int j=0;j<14;++j)
            if (((x+pot[w+2]*t+meta)>>j)&1) t+=1<<j;
        int w16=w;
        N y=x+pot[w+2]*t;
        for (int j=16;j<30;++j) {
            w+=y%2;
            y=(y%2 ? 3*y+1 : y)/2;
        }
        Filas hist{};
        Fila fila{};
        visita.origen(r,x,w16,t,fila,hist);
        assert(fila[0]==1 && fila[9]==hist[w][y%729][0]+hist[w][y%729][1]);
#else
        Perfil z;
        z.abrir(f);
        int r=z.r;
        int w16=0;
        U X=r;
        for (int j=0;j<16;++j) {
            if (X%2) {
                X=3*X+1;
                ++w16;
            }
            X/=2;
        }
        assert(w16>=11 && w16<=16);
#ifdef UNOS
        constexpr int meta=1;
#else
        constexpr int extras[]={0,2,3,5,6,8};
        int d=extras[w16-11];
        const int meta=5*(1<<d);
#endif
        int t=0;
        while ((X+pot[w16+2]*t+meta)%16384) ++t;
        assert(t<16384);
        U n=r+inicial*t,y=n;
        int w=0,s16=-1;
        for (int j=0;j<30;++j) {
            if (j>=16 && s16<0 && y%3==1) s16=y%2;
            if (y%2) {
                ++w;
                y=3*y+1;
            }
            y/=2;
            assert(pot[w]>=(U(2)<<j));
        }
        Hist hist{};
        z.centros.iniciar(t,n,y,w+2);
        if (!z.centros.todas) {
            z.iz.iniciar(t,n,y/3,w+1);
            z.de.iniciar(t,n,3*y+y%3,w+3);
            for (int s:{0,1}) z.sumar(s16<0?s:s16,s,w,y%729,hist);
        }
#endif
        assert(f && y%3 && w<=30);
        cout<<r<<','<<w16<<',';
#ifdef UNOS
        assert(w==w16+14 && y%729==728);
#else
        cout<<d<<',';
#endif
        cout<<t<<','<<w<<','<<y%729<<','
            <<hist[w][y%729][0]<<','<<hist[w][y%729][1]<<'\n';
    }
    int otro;
    assert(!(f>>otro) && f.eof());
}
