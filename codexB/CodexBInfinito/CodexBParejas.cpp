// Codex B. Refinar siete recuentos cortos de la prueba de 14 tritos.
// La bifurcación se hace por el bit de t, no por la paridad de T^j x.
#include "CodexBComun.hpp"
using namespace codexb;
namespace {
struct Ruta{
    I z,a;
    int w;
    bool aviso;
};
struct Lista{array<Ruta,6> v{};int n=0;};
constexpr int H=42;
I D0;
N total;
unsigned long hojas;
const Tabla tabla("CodexBTabla42.bin",43,4,5);

bool paso(Ruta u,int j,int b,bool rival,Ruta& v){
    const I z=u.z+b*tres[u.w+2];
    const bool impar=z%2;
    if(u.w+impar<piso[j+1])return false;
    const bool marca=rival&&(u.aviso||u.w==piso[j]);
    if(marca&&z%3==1&&!impar)return false;
    const I a=impar?3*u.a:u.a+(I(1)<<j);
    v={impar?(3*z+1)/2:z/2,a,u.w+impar,marca&&z%3==2};
    if(!rival)return 8*v.a<=5*tres[v.w];
    // G <= C + U_D. La potencia de tres común nunca excede 3^42.
    const int w=max(v.w,16);
    return 8*v.a*tres[w-v.w]<=5*tres[w]+8*D0*65536*tres[w-16];
}
void baja(int j,Ruta x,Ruta y,const Lista& a){
    if(j==H){
        hojas++;
        assert(y.w>=17&&y.z%3!=0);
        const I centro=D0*65536*tres[y.w-16]-y.a;
        const int lo=techo(S*(centro-65536*tres[y.w-17]),tres[y.w])-150;
        const int hi=suelo(S*centro,tres[y.w])+S*5/8;
        const int c=(y.z%3==1?2:0)+int(y.aviso);
        const N ny=tabla.franja(y.w,c,lo,hi);
        const int ex=S*5/8-techo(S*x.a,tres[x.w]);
        const N nx=tabla.cdf(x.w,4,ex);
        total+=min(nx,ny);
        return;
    }
    for(int b:{0,1}){
        Ruta xx{},yy{};
        if(!paso(x,j,b,false,xx)||!paso(y,j,b,true,yy))continue;
        Lista nueva;
        bool vale=true;
        for(int i=0;i<a.n;i++){
            Ruta t{};
            if(!paso(a.v[i],j,b,false,t))continue;
            if(t.w>=xx.w){
                int s=t.w-xx.w;
                I d=tres[s]*(xx.z+1)-(t.z+1);
                if(0<=d&&d<(I(1)<<s)){vale=false;break;}
            }
            nueva.v[nueva.n++]=t;
        }
        if(vale)baja(j+1,xx,yy,nueva);
    }
}
}
int main(){
    preparar();
    // El mismo par de paridades se obtiene en todo padre a traslación
    // por un número impar de veces el parámetro. Se usa a=8.
    const I x=8*tres[16];
    Lista a;
    for(int i=1;i<=6;i++)a.v[a.n++]={x/tres[i]-1,0,16-i,false};
    for(auto [g,d]:vector<pair<int,int>>{{4,729},{5,1458},{5,2187},{6,729},
                                         {6,1458},{2,1215},{3,162}}){
        assert(d%tres[g]==0);
        D0=d;
        total=0;
        hojas=0;
        baja(16,Ruta{x-1,0,16,false},Ruta{(x-d)/tres[g]-1,0,16-g,false},a);
        cout<<g<<' '<<d<<' '<<hojas<<' '<<total<<endl;
    }
}
