// Codex B. Segundo recorrido de los candidatos, por residuos binarios
// y diferencias de órbitas. Reproduce las cuentas de Altas y Parejas.
#include "CodexBComun.hpp"
using namespace codexb;
namespace {
const N tope=((N(140)<<373)+999999999)/1000000000;
struct Punto{int w,estado; I a;};

bool transicion(Punto& u,int bit,int j){
    // Un signo pendiente se propaga hasta el primer resto 1.
    bool uno=(u.estado>=2), aviso=(u.estado%2||u.w==piso[j]);
    if(!bit && aviso && uno)return false;
    u.estado=(aviso&&!uno)+2*(!bit&&!uno);
    u.a=bit?u.a*3:u.a+(I(1)<<j);
    u.w+=bit;
    return u.w>=piso[j+1];
}

void altas(int a,const Tabla& t){
    constexpr int K=34;
    const I paso=I(1)<<K;
    for(int q=2;q<=11;q++){
        const I den=tres[16+q];
        const int m=tres[q-2],pares=159-q;
        unsigned long cant=0,ceros=0,omitidos=0;
        N total;
        const I num=paso*tres[16];
        const I abajo=65536*den;
        const int l=-int((num+abajo-1)/abajo);
        const int h=int(num*(pares+2)/(2*abajo))+1;
        const I d2=2*abajo*tres[17];
        const I low=-((5*num*tres[17]+4*d2-1)/(4*d2));
        const I high=num*(pares*tres[17]+2*65536)/d2;
        for(int r=0;r<m;r++){
            const I Y=num*(a+9*r);
            const I f=Y%den;
            for(int s=l;s<=h;s++){
                if(s<low||s>high)continue;
                // No se utiliza el origen entero. La palabra de paridades
                // se determina sólo por los 34 bits bajos del visitante.
                unsigned long z=(Y/den-s-1+paso)%paso;
                int p=0;
                I e=0;
                bool activo=false,uno=false,ok=true;
                for(int i=0;i<K;i++){
                    const int bit=z%2;
                    if(p>0 && (tres[p-1]<<18)<(tres[q]<<i))activo=true;
                    if(uno && activo && !bit){ok=false;break;}
                    if(uno)activo=false;
                    uno=(!uno && !bit);
                    e=bit?3*e:e+(I(1)<<i);
                    z=bit?(3*z+1)/2:z/2;
                    p+=bit;
                    if((tres[p]<<18)<(tres[q]<<(i+1))){ok=false;break;}
                }
                if(!ok)continue;
                const int g=16+q-p;
                const I v=tres[max(-g,0)]*(den*s+f)-tres[max(g,0)]*e;
                assert(v%paso==0);
                const I d=v/paso;
                const I u=65536*d;
                const I b=tres[16+max(0,-g)];
                if(8*u< -5*b || 2*u*tres[17]>b*(pares*tres[17]+2*65536))continue;
                if(d==0 && g>0){omitidos++;continue;}
                cant++;
                if(d==0){ceros++;total+=tope;continue;}
                assert(d%tres[max(g,0)]==0);
                const int residuo=int(((-1-d/tres[max(g,0)])%3+3)%3);
                assert(residuo!=0 && (residuo==1)==uno);
                const int A=techo(S*(u*tres[17]-65536*b),b*tres[17])-pares;
                const int B=suelo(S*(8*u+5*b),8*b);
                const N x=t.franja(16-g,residuo==1?2:0,A,B);
                total+=min(x,tope);
            }
        }
        cout<<a<<' '<<q<<' '<<m<<' '<<cant<<' '<<ceros<<' '<<omitidos<<' '
            <<tope*ceros<<' '<<total<<'\n';
    }
}

struct R{int g;I d,ey;};
struct V{R t[6];int n;};
I D;
N suma;
unsigned long hojas;

I siguiente(I d,int g,int k,int i,int b){
    I v=d*tres[i+max(-k,0)-max(-g,0)]+(1-i)*tres[max(-k,0)]-(1-b)*tres[max(k,0)];
    assert(v%2==0);
    return v/2;
}

void dfs(int j,int w,I x,I d,Punto y,const V& v,const Tabla& t){
    if(j==42){
        hojas++;
        const int m=suelo(S*(5*tres[w]-8*x),8*tres[w]);
        I n=D*65536*tres[y.w-16]-y.a;
        int l=techo(S*(n-65536*tres[y.w-17]),tres[y.w])-150;
        int h=suelo(S*(8*n+5*tres[y.w]),8*tres[y.w]);
        suma+=min(t.cdf(w,4,m),t.franja(y.w,y.estado,l,h));
        return;
    }
    for(int i=0;i<2;i++){
        int b=(d+i)%2!=0;
        Punto u=y;
        if(!transicion(u,b,j))continue;
        if(8*u.a*tres[16]>tres[u.w]*(D*8*65536+5*tres[16]))continue;
        I nx=i?3*x:x+(I(1)<<j);
        if(8*nx>5*tres[w+i]||w+i<piso[j+1])continue;
        V vv{};
        bool pasa=true;
        for(int k=0;k<v.n;k++){
            auto [g,l,e]=v.t[k];
            int bit=(l+i)%2!=0;
            int gg=g+i-bit;
            I a=bit?3*e:e+(I(1)<<j);
            if(w+i-gg<piso[j+1]||8*a>5*tres[w+i-gg])continue;
            I dd=siguiente(l,g,gg,i,bit);
            if(gg<=0 && dd>=0 && dd<(I(1)<<-gg)){pasa=false;break;}
            vv.t[vv.n++]={gg,dd,a};
        }
        if(pasa)dfs(j+1,w+i,nx,siguiente(d,w-y.w,w+i-u.w,i,b),u,vv,t);
    }
}

void parejas(){
    Tabla t("CodexBTabla42.bin",43,4,5);
    V v{};
    for(int i=1;i<=6;i++)v.t[v.n++]={i,0,0};
    for(auto [g,d]:vector<pair<int,int>>{{4,729},{5,1458},{5,2187},{6,729},
                                         {6,1458},{2,1215},{3,162}}){
        D=d;hojas=0;suma=0;
        int z=((-1-d/tres[g])%3+3)%3;
        dfs(16,16,0,d,Punto{16-g,z==1?2:0,0},v,t);
        cout<<g<<' '<<d<<' '<<hojas<<' '<<suma<<'\n';
    }
}
}
int main(int argc,char**argv){
    assert(argc==2);
    preparar();
    int a=stoi(argv[1]);
    if(a==0)parejas();
    else altas(a,Tabla("CodexBTabla16.bin",33,16,4));
}
