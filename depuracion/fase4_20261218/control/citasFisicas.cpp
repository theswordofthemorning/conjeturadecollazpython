// Control por enteros de las dos aportaciones sobre la consulta a 46.
#define SOLO_CONSULTA
#include "sitios.cpp"
#include <sstream>
#include <string>
#include <set>

using Fila=vector<Entero>;
vector<Fila> leer(const char *p,int n) {
    ifstream f(p);
    string s;
    getline(f,s);
    vector<Fila> tabla;
    while (getline(f,s)) {
        replace(s.begin(),s.end(),',',' ');
        istringstream a(s);
        Fila datos(n);
        for (auto &k:datos) {a>>k; assert(a);}
        tabla.push_back(datos);
    }
    return tabla;
}
Grande siguiente(Grande y) {return y&1?(3*y+1)/2:y/2;}

struct Camino {
    Grande sitios[47];
    int pesos[47];
    explicit Camino(Entero t,Entero r) {
        sitios[0]=r+Grande(589824)*t;
        pesos[0]=0;
        for (int h=0;h<46;++h) {
            sitios[h+1]=siguiente(sitios[h]);
            pesos[h+1]=pesos[h]+(sitios[h]&1);
        }
    }

    int queda(const Consulta &precios,int D,int s) const {
        for (int j=46;j>=30;--j) {
            int d=min(D,6+pesos[j]-pesos[30]);
            Grande x=sitios[j];
            if (j<46 && x%3==1) s=x%2;
            int u=s?1:-1;
            Grande lateral=s?3*x+x%3:x/3;
            int b=precios.exigir(j-30,x%modulos[d],d);
            int a=precios.exigir(j-30,lateral%modulos[d+u],d+u);
            if (pesos[j]<b || pesos[j]+u<a) return -1;
        }
        return s;
    }
};

Entero indice(Entero r,Entero x,int largo) {
    // Ajustar de un bit en uno el sitio T^16.
    Entero t=0;
    for (int j=0;j<largo;++j) {
        Grande y=r+Grande(589824)*t;
        for (int h=0;h<16;++h) y=siguiente(y);
        if (((y^x)>>j)&1) t+=Entero(1)<<j;
    }
    return t;
}

int main(int argc,char **argv) {
    if (argc!=3 && argc!=4) return 1;
    ofstream g;
    if (argc==4) {
        g.open(argv[3]);
        g.exceptions(ios::badbit|ios::failbit);
        g<<"w,z,final,cinco\n";
    }
    Consulta q;
    auto cinco=leer(argv[1],9), ciudad=leer(argv[2],8);
    assert(cinco.size()==45 && ciudad.size()==6800);
    for (int D:{6,22}) {
        Entero suma=0, unidades=0;
        Entero quitar[47][2][2]{};
        set<int> cantidad[9], casas;
        for (const auto &f:cinco) {
            Entero r=f[0];
            int k=f[1];
            if (k<3) {assert(!f[7]);continue;}
            // 9X+50 ≡ 2^(4+3k) mod 2^(6+3k).
            int l=6+3*k;
            Entero x=0;
            for (int j=0;j<l;++j)
                if ((((9*x+50)>>(j))&1)==unsigned(j!=l-2)) x+=Entero(1)<<j;
            Entero t0=indice(r,x,l);
            int pasan=0;
            for (Entero t=t0;t<1u<<30;t+=1u<<l) {
                Camino c(t,r);
                assert((9*c.sitios[16]+50)%(1u<<l)==1u<<(l-2));
                for (int final:{0,1}) {
                    int s=c.queda(q,D,final);
                    if (s>=0) {
                        ++pasan;
                        suma+=f[5+s];
                        quitar[c.pesos[46]][c.sitios[46]%3-1][final]+=f[5+s];
                    }
                }
            }
            cantidad[k].insert(pasan);
        }
        for (const auto &f:ciudad) {
            if (!f[7]) continue;
            Entero r=f[0];
            int d=f[2];
            for (int k=0;;++k) {
                int j0=16+d+3*k;
                if (j0+5<=46) continue;
                Entero u=k%2?5:13;
                Entero x=((2*u<<(3*k))-5)<<d;
                Entero t=indice(r,x,d+3*k+5);
                Camino c(t,r);
                assert(t%16384==f[3] && c.sitios[30]%729==f[5] && c.pesos[30]==int(f[4]));
                Grande y=c.sitios[46];
                while (y%3==2) y=siguiente(y);
                assert(y%3==1);
                int s=c.queda(q,D,y%2);
                if (s>=0) {
                    assert(s==1);
                    casas.insert(r);
                    // Expresar el aporte en partes de 1/(64*7) de una unidad a H=46.
                    assert(d+3*k<=32);
                    unidades+=f[7]*(j0>=46?8:7)*(1u<<(32-d-3*k));
                }
                if (j0>=46) break;
            }
        }
        if (argc==4 && D==22)
            for (int w=0;w<=46;++w) for (int z:{0,1}) for (int u:{0,1}) {
                Entero n=quitar[w][z][u];
                if (n) g<<w<<','<<z<<','<<u<<','<<n<<"\n";
            }
        cout<<D;
        for (int k=3;k<=8;++k) {
            assert(cantidad[k].size()==1);
            cout<<','<<*cantidad[k].begin();
        }
        cout<<','<<suma<<','<<casas.size()<<','<<unidades<<"\n";
    }
}
