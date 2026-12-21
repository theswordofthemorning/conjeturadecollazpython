// Recuento alternativo a la unión por tritos invertidos de Codex B.
// Para cada nodo se cuentan las hojas permitidas de su subárbol.
// Los testigos de un desplazamiento se procesan de menor a mayor nivel.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <map>
#include <vector>
#include <utility>
#include <iostream>
#include <stdexcept>

namespace columnas {
using namespace std;
using A=__int128_t;
using U=uint64_t;
using Clave=pair<int,int64_t>;
using Marca=pair<int,int>;
constexpr int B=14;
constexpr int BLOQUE=12;
A tres[48];
int pot[B+1];
vector<int> uso[B+1], hojas[B+1];
map<Clave,vector<Marca>> grupos;

struct Sitio {
    A y;
    int w;
    bool aviso;
};
int piso[42];
bool continuar(Sitio &s,int inicio,int k) {
    for (int j=inicio;j<k;j++) {
        if (j>0 && s.w==piso[j]) s.aviso=true;
        bool bit=(s.y&1);
        if (s.aviso && s.y%3==1) {
            if (!bit) return false;
            s.aviso=false;
        }
        s.w+=int(bit);
        if (s.w<piso[j+1]) return false;
        s.y=bit?(3*s.y+1)/2:s.y/2;
    }
    return true;
}

void preparar() {
    tres[0]=1;
    for (int w=1;w<48;w++) tres[w]=3*tres[w-1];
    for (int b=0;b<=B;b++) {
        pot[b]=int(tres[b]);
        uso[b].assign(pot[b],0);
        hojas[b].assign(pot[b],0);
    }
}

void desplazamiento(int a,int e) {
    A den=tres[max(0,e)];
    A num=tres[max(0,-e)];
    int k=0;
    while (2*num<=65536*den) {num*=2;++k;}
    // El precio es num/(65536*den).
    if (3*num<2*65536*den) return;
    assert(0<=k && k<=41 && num<=65536*den);
    for (int j=0;j<=k;++j) {
        piso[j]=0;
        while (tres[piso[j]]*num<(65536*den<<j)) ++piso[j];
    }
    int h=min(k,BLOQUE);
    const int mascara=(1<<h)-1;
    array<Sitio,1<<BLOQUE> bloque;
    for (int r=0;r<=mascara;r++) {
        Sitio s{r,0,false};
        if ((k && !(r%2))||!continuar(s,0,h)) s.w=-1;
        bloque[r]=s;
    }
    int b=max(0,e-2);
    for (int q=0;q<pot[b];q++) {
        int v=a+9*q;
        A X=tres[16]*v;
        A producto=num*v;
        U origen=U(producto/den);
        assert(origen>80);
        int desde=e?((den-producto%den)*65536*8<=5*num?-1:0):1;
        for (int s=desde;s<=75;s++) {
            U y=origen-U(s+1);
            Sitio p=bloque[y&mascara];
            if (p.w<0) continue;
            p.y+=(y>>h)*tres[p.w];
            if (!continuar(p,h,k)) continue;
            int g=16+e-p.w;
            assert(-9<=g && g<=6);
            A D=X*tres[max(0,-g)]-(p.y+1)*tres[max(0,g)];
            if (D==0) {
                if (g<=0) uso[b][q]=-1;
                continue;
            }
            A div=tres[16+max(0,-g)];
            if (8*65536*D< -5*div) continue;
            if (65536*D>75*div+65536*div/tres[17]) continue;
            assert(A(int64_t(D))==D);
            grupos[{g,int64_t(D)}].emplace_back(b,q);
        }
    }
}

void unir(int a) {
    // Un solo recorrido de todos los nodos de las columnas de un padre.
    for (int b=1;b<=B;b++) for (int q=0;q<pot[b];q++)
        if (uso[b-1][q%pot[b-1]]<0) uso[b][q]=-1;
    for (int q=0;q<pot[B];q++) hojas[B][q]=(uso[B][q]==0);
    for (int b=B;b>0;b--) for (int q=0;q<pot[b];q++)
        hojas[b-1][q%pot[b-1]]+=hojas[b][q];
    cout<<a<<" 0 0 "<<hojas[0][0]<<'\n';
    int id=0;
    for (const auto &it:grupos) {
        ++id;
        int suma=0, previo=0;
        for (auto [b,q]:it.second) {
            assert(b>=previo);previo=b;
            if (!hojas[b][q]) continue;
            bool repetir=false;
            for (int i=b;i>=0;i--)
                if (uso[i][q%pot[i]]==id) {repetir=true;break;}
            if (!repetir) {
                suma+=hojas[b][q];
                uso[b][q]=id;
            }
        }
        assert(suma<=hojas[0][0]);
        if (suma>0) cout<<a<<' '<<it.first.first<<' '<<it.first.second<<' '<<suma<<'\n';
    }
}
} // namespace columnas

int main(int argc,char **argv) {
    using namespace columnas;
    if (argc!=2) throw invalid_argument("a de 65536a-1");
    int a=stoi(argv[1]);
    if (a!=1 && a!=4 && a!=5 && a!=7 && a!=8) throw invalid_argument("a no admitido");
    preparar();
    for (int e=-10;e<=16;e++) desplazamiento(a,e);
    unir(a);
}
