// Resolver únicamente consultas en el paso 389 con los ocho finales.
#define EXPORTAR_PUERTO
#ifdef PROGRAMA_B
#include "palabrasSigno.cpp"
#else
#include "unSigno.cpp"
#endif

int main(){
#ifdef PROGRAMA_B
    using namespace PalabrasSigno;
    preparar(13);
#else
    iniciar(13);
#endif
    int j,w,z,f;
    while(std::cin>>j>>w>>z>>f){
        assert(j==389&&w>=246&&w<=258&&z>0&&z<1594323&&z%3);
#ifdef PROGRAMA_B
        int s=condensar(z,f);
        bool viva=false;
        if(s>=0)for(int p=0;p<8;++p)
            viva|=final(z,w,estado(z,s),p);
#else
        bool viva=alcanza(389,w,z,bandera(z,f));
#endif
        std::cout<<j<<' '<<w<<' '<<z<<' '<<f<<' '<<viva<<'\n';
    }
    assert(std::cin.eof());
}
