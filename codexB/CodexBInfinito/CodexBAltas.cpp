// Codex B. Todos los sufijos de longitud J+18 de una posible visita nueva.
// Para cada q se cuentan columnas en t módulo 3^(q-2).
#include "CodexBComun.hpp"
using namespace codexb;

namespace {
constexpr int c=18,k=16+c;
const N maximo=((N(140)<<373)+999999999)/1000000000;
const Tabla tabla("CodexBTabla16.bin",33,16,4);

void recorrer(int a,int q){
    const I L=I(1)<<c,M=tres[q];
    const int n=M/9, pares=J+c-W-q;
    assert(n>0 && M<L);
    const int desde=suelo(-5*L,8*M);
    const int hasta=suelo(L*(pares*tres[17]+2*65536),2*M*tres[17]);
    int minimo[k+1]={};
    for(int i=1;i<=k;i++){
        while(L*tres[minimo[i]]<(M<<i)) minimo[i]++;
    }
    N suma, nulos;
    unsigned long cantidad=0,ceros=0,eliminados=0;
    for(int t=0;t<n;t++){
        const I X1=tres[16]*(a+9*(t+n));
        const long base=((I(a+9*(t+n))<<k)/M);
        assert(base>hasta+1 && base-desde<(1L<<36));
        for(long s=desde;s<=hasta;s++){
            uint64_t y=base-1-s;
            int w=0;
            bool aviso=false, vive=true;
            // Se olvida cualquier aviso anterior al primer impar del sufijo.
            for(int i=0;i<k;i++){
                if(w>0 && w==minimo[i])aviso=true;
                if(aviso&&y%3==1){
                    if(y%2==0){vive=false;break;}
                    aviso=false;
                }
                if(y%2){y=(3*y+1)/2;w++;}
                else y/=2;
                if(w<minimo[i+1]){vive=false;break;}
            }
            if(!vive)continue;
            const int g=16+q-w;
            assert(-16<=g && g<=5 && y%3!=0);
            const I D=tres[max(-g,0)]*X1-tres[max(g,0)]*(y+1);
            // u/d = U_D y delta/d = 2^16/3^17.
            const I u=3*65536*D,d=tres[17+max(-g,0)];
            const I delta=65536*tres[max(-g,0)];
            if(8*u< -5*d || 2*(u-delta)>pares*d)continue;
            if(!D && g>0){eliminados++; continue;}
            cantidad++;
            if(!D){
                ceros++;
                nulos+=maximo;
                suma+=maximo;
                continue;
            }
            const int lo=techo(S*(u-delta),d)-pares;
            const int hi=suelo(S*u,d)+S*5/8;
            const int estado=y%3==1?2:0;
            const N riesgo=tabla.franja(16-g,estado,lo,hi);
            suma+=min(maximo,riesgo);
        }
    }
    cout<<a<<' '<<q<<' '<<n<<' '<<cantidad<<' '<<ceros<<' '<<eliminados<<' '
        <<nulos<<' '<<suma<<'\n';
}
} // namespace
int main(int argc,char**argv){
    assert(argc==2);
    preparar();
    const int a=stoi(argv[1]);
    assert(a==1||a==4||a==5||a==7||a==8);
    for(int q=2;tres[q]<(I(1)<<c);q++)recorrer(a,q);
}
