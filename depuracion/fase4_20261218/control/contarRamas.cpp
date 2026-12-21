// Se coteja cada clase reducida, además de los ocho recuentos por
// padre y profundidad. Los 21 cruces de una sola columna se repiten
// dentro de esa columna sin perder la altura original.
#include "semillasRamas.cpp"
#include "progresionRamas.cpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <omp.h>

namespace {
using namespace std;
using Fila=array<int,8>;
using Grupo=SemillasRamas::Grupo;
struct Informe {
    array<Fila,15> cuenta{};
    vector<int> cambios;
};
array<int,16> m{};
array<int,2187> inversa{};
int espejo(int t) {return inversa[t%2187]*2187+inversa[t/2187];}

// Ascenso por tritos. En cada rama sólo hace falta recordar el
// cambio más reciente de cualquiera de las tres condiciones.
Informe ascender(const Grupo& grupos,int k,vector<unsigned char>& memoria) {
    Informe q;
    for(int a=0;a<=k;++a) {
        Fila& f=q.cuenta[a];
        if(!a)f[0]=1;
        else for(int i=0;i<8;++i) f[i]=3*q.cuenta[a-1][i];
        vector<int> nuevos;
        auto cabecera=memoria.data()+m[a]/2;
        for(int i=0;i<3;++i) for(int t:grupos[i][a]) {
            assert(t>=0&&t<m[a]);
            if(!cabecera[t])nuevos.push_back(t);
            cabecera[t]|=1<<i;
        }
        for(int t:nuevos) {
            int previo=0;
            for(int j=a-1;j>=0 && !previo;--j)previo=memoria[m[j]/2+t%m[j]];
            int actual=cabecera[t]|previo;
            f[previo]--; f[actual]++;
            cabecera[t]=actual;
            if(actual!=previo)q.cambios.push_back(128*espejo(t)+8*a+(actual^previo));
        }
    }
    for(int a=0;a<=k;++a)
        for(auto& l:grupos)
            for(int t:l[a])memoria[m[a]/2+t]=0;
    sort(q.cambios.begin(),q.cambios.end());
    return q;
}

// Al invertir los catorce tritos, cada condición es un intervalo
// contiguo, disjunto o incluido en otra condición precedente.
Informe intervalos(const Grupo& grupos,int k) {
    vector<int> lista;
    for(int a=0;a<=k;++a)for(int i=0;i<3;++i)
        for(int t:grupos[i][a])lista.push_back(128*espejo(t)+8*a+(1<<i));
    sort(lista.begin(),lista.end());
    Informe q;
    q.cuenta[0][0]=1;
    vector<pair<int,int>> pila={{m[14],0}};
    for(size_t j=0;j<lista.size();) {
        int clave=lista[j]/8,a=clave%16,r=clave/16,etiqueta=0;
        while(j<lista.size()&&lista[j]/8==clave)etiqueta|=lista[j++]%8;
        while(pila.back().first<=r)pila.pop_back();
        int antes=pila.back().second,despues=antes|etiqueta;
        if(antes!=despues) {
            q.cuenta[a][antes]--;
            q.cuenta[a][despues]++;
            q.cambios.push_back(8*clave+(antes^despues));
            assert(r%m[14-a]==0 && r+m[14-a]<=pila.back().first);
            pila.push_back({r+m[14-a],despues});
        }
    }
    for(int i=1;i<=k;++i)for(int j=0;j<8;++j)q.cuenta[i][j]+=3*q.cuenta[i-1][j];
    return q;
}

Grupo fijar(const Grupo& g,int b,int resto) {
    Grupo v;
    for(int i=0;i<3;++i)for(int a=0;a<=14;++a)for(int t:g[i][a]) {
        if(a<=b) {
            if(resto%m[a]==t)v[i][0].push_back(0);
        } else if(t%m[b]==resto)v[i][a-b].push_back(t/m[b]);
    }
    return v;
}

void cotejar(ostringstream& salida,int r,int b,const Grupo& uno,const Grupo& dos,
             vector<unsigned char>& memoria) {
    auto x=ascender(uno,14-b,memoria);
    auto y=intervalos(dos,14-b);
    assert(x.cambios==y.cambios && x.cuenta==y.cuenta);
    for(int a=0;a<=14-b;++a) {
        salida<<r<<','<<b<<','<<b+a;
        int total=0;
        for(int n:x.cuenta[a]) {
            assert(n>=0);
            salida<<','<<n;
            total+=n;
        }
        assert(total==m[a]);
        salida<<'\n';
    }
}

struct Entrada {int r,b=0,t=0;};
} // namespace

int main(int argc,char**argv) {
    assert(argc==4);
    int hilos=stoi(argv[3]);
    assert(1<=hilos&&hilos<=12);
    m[0]=1;
    for(int i=1;i<=15;++i)m[i]=3*m[i-1];
    for(int i=1;i<2187;++i) {
        int y=i;
        for(int j=0;j<7;++j) {inversa[i]=3*inversa[i]+y%3; y/=3;}
    }
    vector<Entrada> datos;
    ifstream f(argv[1]);
    int r,a;
    while(f>>r) {
        for(int h=0;h<4;++h)f>>a;
        assert(f && 1<r && r<589824);
        datos.push_back({r});
    }
    assert(f.eof() && datos.size()==6800);
    ifstream extras(argv[2]);
    string linea;
    getline(extras,linea);
    int sublistas=0;
    while(getline(extras,linea)) {
        replace(linea.begin(),linea.end(),',',' ');
        int b,t;
        istringstream l(linea);
        l>>r>>t>>b;
        assert(l);
        if(b>0) {
            auto v=find_if(datos.begin(),datos.end(),[=](Entrada e){return e.r==r;});
            assert(v!=datos.end() && !v->b && b<=14);
            v->b=b;
            v->t=t%m[b];
            ++sublistas;
        }
    }
    assert(extras.eof() && sublistas==21);
    SemillasRamas::Regla semillas;
    ProgresionRamas::Paso paso;
    vector<string> salidas(datos.size());
    #pragma omp parallel num_threads(hilos)
    {
        vector<unsigned char> memoria(m[15]/2,0);
        #pragma omp for schedule(dynamic,4)
        for(size_t i=0;i<datos.size();++i) {
            auto [r0,b,t]=datos[i];
            auto x=semillas.clases(r0),y=paso.clases(r0);
            ostringstream salida;
            cotejar(salida,r0,0,x,y,memoria);
            if(b)cotejar(salida,r0,b,fijar(x,b,t),fijar(y,b,t),memoria);
            salidas[i]=salida.str();
        }
    }
    cout<<"padre,fijos,nivel,libre,izquierda,derecha,doble,d,di,dd,di_d\n";
    for(const auto& s:salidas)cout<<s;
}
