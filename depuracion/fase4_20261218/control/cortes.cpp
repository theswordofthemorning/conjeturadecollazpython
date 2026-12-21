// Antes de cribar los signos se escoge la misma clase de n en ambos cálculos.
#ifdef BLOQUES
#include "marcas30.hpp"
#else
#include "contrastar30.hpp"
#endif

int main(int argc, char **argv) {
    if (argc!=2) return 1;
    ifstream f(argv[1]);
    for (int j=1;j<int(size(pot));++j) pot[j]=3*pot[j-1];
#ifdef BLOQUES
    precision=7;
    Formas formas;
#endif
    cout<<"r,k,ramas,altas,sin_f2,signo0,signo1,libres,unidades\n";
    for (int i=0;i<5;++i) {
#ifdef BLOQUES
        int r,l;
        f>>r>>l;
        Bolsas bolsa;
        bolsa.iniciar(f,7);
        Consulta visita(formas,bolsa);
        N x=r;
        for (int j=0;j<16;++j) x=(x%2 ? 3*x+1 : x)/2;
#else
        Perfil z;
        z.abrir(f);
        int r=z.r;
#endif
        assert(f && r%65536==15775);
        for (int k=0;k<=8;++k) {
            int ramas=0,altas=0,abiertas=0;
            uint64_t suma[2]{};
            int largo=6+3*k;
#ifdef BLOQUES
            // Resolver una congruencia de pendiente impar bit a bit.
            uint64_t t0=0, periodo=uint64_t(1)<<largo;
            for (int h=0;h<largo;++h)
                if (((9*(x+pot[13]*t0)+50-periodo/4)>>h)&1) t0+=uint64_t(1)<<h;
            for (uint64_t t=t0%16384;t<16384;t+=periodo) {
                Filas hist{};
                Fila fila{};
                visita.origen(r,x,11,int(t),fila,hist);
                ++ramas;
                altas+=fila[0];
                abiertas+=fila[1];
                if (!fila[1]) continue;
                N y=x+pot[13]*t;
                int w=11;
                for (int j=16;j<30;++j) {
                    w+=y%2;
                    y=(y%2 ? 3*y+1 : y)/2;
                }
                for (int s:{0,1}) suma[s]+=hist[w][y%729][s];
                assert(hist[w][y%729][0]+hist[w][y%729][1]==fila[9]);
            }
            int signo=k<3 ? -1 : int(k>=4);
#else
            // Todas las terminaciones y filtro directo por la segunda imitación.
            int signo=-2;
            for (int t=0;t<16384;++t) {
                U n=r+inicial*t, y=n;
                int w=0, s16=-1;
                bool bajo=false, entra=true;
                for (int j=0;j<30;++j) {
                    if (j==16) {
                        int m=1<<min(largo,14);
                        if ((9*y+50)%m!=((1ULL<<(largo-2))%m)) { entra=false; break; }
                    }
                    if (j>=16 && s16<0 && y%3==1) s16=y%2;
                    w+=y%2;
                    y=(y%2 ? 3*y+1 : y)/2;
                    if (pot[w]<(U(2)<<j)) bajo=true;
                }
                if (!entra) continue;
                ++ramas;
                assert(s16==1);
                if (k<=2) signo=-1;
                else {
                    // Usar el representante real, incluso si faltaban bits en t.
                    U v=n;
                    for (int j=14;j<largo;++j) {
                        U a=v;
                        for (int h=0;h<16;++h) a=(a%2 ? 3*a+1 : a)/2;
                        if (((9*a+50-(1ULL<<(largo-2)))>>j)&1) v+=inicial<<j;
                    }
                    for (int h=0;h<30;++h) v=(v%2 ? 3*v+1 : v)/2;
                    for (int j=14;j<largo;++j) {
                        if (v%3==1) { signo=v%2; break; }
                        v=(v%2 ? 3*v+1 : v)/2;
                    }
                    assert(signo>=0);
                }
                if (bajo) continue;
                ++altas;
                z.centros.iniciar(t,n,y,w+2);
                if (z.centros.todas) continue;
                ++abiertas;
                z.iz.iniciar(t,n,y/3,w+1);
                z.de.iniciar(t,n,3*y+y%3,w+3);
                Hist hist{};
                for (int s:{0,1}) {
                    z.sumar(s16,s,w,y%729,hist);
                    suma[s]+=hist[w][y%729][s];
                }
            }
#endif
            assert(ramas==(1<<max(14-largo,0)));
            uint64_t libres=signo<0 ? suma[0]+suma[1] : 2*suma[signo];
            cout<<r<<','<<k<<','<<ramas<<','<<altas<<','<<abiertas<<','
                <<suma[0]<<','<<suma[1]<<','<<libres<<','<<2*ramas*pot[14]<<'\n';
        }
    }
    int otro;
    assert(!(f>>otro) && f.eof());
}
