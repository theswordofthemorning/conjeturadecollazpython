// Codex B. Tablas enteras acumuladas. Un polinomio por peso y por estado.
// Los coeficientes se empaquetan en base 2^384, mayor que 2^373.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <gmpxx.h>

namespace {
using N=mpz_class;
constexpr int J=389, W=248, S=1024, B=384;
static_assert(GMP_NUMB_BITS==64);
constexpr int M=410;
N tres[M];

void guardar(std::ostream& f,const N& v,int longitud){
    assert(v>=0 && mpz_sizeinbase(v.get_mpz_t(),2)<=size_t(B)*longitud);
    std::vector<mp_limb_t> t(6*longitud);
    size_t n;
    mpz_export(t.data(),&n,-1,sizeof(mp_limb_t),0,0,v.get_mpz_t());
    assert(n<=t.size());
    f.write(reinterpret_cast<const char*>(t.data()),sizeof(mp_limb_t)*t.size());
}

void tabla(int fin,int limite,int adicional,int estados,const char* archivo){
    const int k=S*limite;
    int piso[J+1]={};
    for(int j=0;j<=J;j++) while(tres[piso[j]]<=(N(1)<<j)) piso[j]++;
    // Los cuatro primeros estados codifican resto 2/1 y aviso apagado/encendido.
    // El quinto, sólo para x, ignora resto y aviso.
    const N finos=((N(1)<<(B*(k+1)))-1)/((N(1)<<B)-1);
    using C=std::array<N,5>;
    std::array<C,M> valor, total;
    for(int w=W;w<=J+adicional;w++){
        for(int c=0;c<estados;c++){
            valor[w][c]=finos;
            total[w][c]=1;
        }
    }
    for(int j=J-1;j>=fin;j--){
        const int inicio=(j==16?10:piso[j]);
        for(int w=inicio;w<=j+adicional;w++){
            const N n=(N(S)<<j)/tres[w];
            assert(n>=0 && n.fits_sint_p());
            const int precio=n.get_si();
            C p, t;
            for(int c=0;c<estados;c++){
                const bool uno=(c==2||c==3), aviso=c<4 && ((c&1)||w==piso[j]);
                const int impar=c==4?4:(!uno && aviso);
                const int par=c==4?4:uno?0:aviso?3:2;
                if(w>=piso[j+1] && !(uno && aviso)){
                    t[c]=total[w][par];
                    if(precio<=k){
                        p[c]=valor[w][par]<<(B*precio);
                        mpz_fdiv_r_2exp(p[c].get_mpz_t(),p[c].get_mpz_t(),B*(k+1));
                    }
                }
                p[c]+=valor[w+1][impar];
                t[c]+=total[w+1][impar];
            }
            valor[w].swap(p);
            total[w].swap(t);
        }
        valor[j+adicional+1]=C{};
    }
    std::ofstream f(archivo,std::ios::binary);
    for(int c=0;c<estados;c++)for(int w=0;w<=fin+adicional;w++){
        assert(total[w][c]<=(N(1)<<(J-fin)));
        guardar(f,valor[w][c],k+1);
        guardar(f,total[w][c],1);
    }
    f.close();
    assert(f);
}
}
int main(){
    tres[0]=1;
    for(int i=1;i<M;i++)tres[i]=tres[i-1]*3;
    tabla(42,4,0,5,"CodexBTabla42.bin");
    // Se extiende el rango de peso inicial desde 26 hasta 32.
    tabla(16,16,16,4,"CodexBTabla16.bin");
    std::cout<<"Dos tablas de coeficientes enteros"<<std::endl;
}
