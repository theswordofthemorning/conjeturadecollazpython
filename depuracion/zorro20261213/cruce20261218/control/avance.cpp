// Propagación hacia delante de la tabla común del corte 30.
// propagacion.hpp contiene las definiciones anteriores a main del control
// lados_directos.cpp, con máximo de peso j en lugar de j-5 (sólo piloto).
#include "propagacion.hpp"

int main(int argc,char** argv) {
    if (argc<3) return 2;
    int h=stoi(argv[2]);
    Modelo p(h,6);
    Dia dia(p,30);
    ifstream f(argv[1]);
    string fila;
    getline(f,fila);
    int filas=0;
    N total=0;
    while (getline(f,fila)) {
        replace(fila.begin(),fila.end(),',',' ');
        istringstream entrada(fila);
        int w,c,s;
        N v;
        entrada>>w>>c>>s>>v;
        assert(entrada && w>=19 && w<=30 && c>0 && c<729 && c%3 && (s==0 || s==1));
        if (v) {
            assert(w>=p.pisos[c][s][30]);
            *dia.celda(c,s,min(w,p.techo))+=v;
        }
        total+=v;
        ++filas;
    }
    assert(filas==11664 && total==261167652556696ULL);
    mpz_class suma=0;
    cout<<"H,terminaciones\n";
    for (int j=30;j<=h;++j) {
        if (j>30) {
            Dia sig(p,j);
            sig.avanzar(p,j,dia);
            dia=move(sig);
        }
        dia.cobrar(p,j,suma);
        if (j==h) cout<<j<<','<<suma<<endl;
        else if (j==30 || j==48 || j==64 || j==128 || j==640) {
            assert(j<p.techo && suma==0);
            mpz_class z=0,a;
            for (int c:p.restos) for (int s:{0,1}) for (int w=dia.minw; w<=dia.maxw; ++w) {
                mpz_import(a.get_mpz_t(),dia.limbs,-1,sizeof(mp_limb_t),0,0,dia.celda(c,s,w));
                z+=a;
            }
            cout<<j<<','<<z<<endl;
        }
        if (j%1024==0) cerr<<j<<endl;
    }
}
