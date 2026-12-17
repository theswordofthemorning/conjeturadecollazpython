// Segunda vía por intersecciones. Comprobar la pertenencia de los
// terminales consultados y volver a medir sólo las entradas de la mitad nueva.
#include "contraste_sumideros.hpp"
#include <map>
#include <array>

int main(int argc,char **argv) {
    if (argc!=4) throw std::invalid_argument("h extra directorio");
    int h=std::stoi(argv[1]), extra=std::stoi(argv[2]);
    if (h<13 || h>21 || (extra!=0 && extra!=5)) throw std::invalid_argument("corte");
    std::string ruta=std::string(argv[3])+"/", sufijo=std::to_string(h);
    int L=2<<h;
    Comparar c(h);
    for (int v=0;v<2*L;++v) {
        Entero a=inicio(v);
        for (int j=0;j<=h+h/5+extra;++j) {
            c.recorrer<true>(a,v);
            a=paso(a);
        }
    }
    using Fila=std::array<int,6>;
    std::map<int,Fila> cuenta;
    for (int v=0;v<2*L;++v) {
        int p=c.raiz(v);
        auto &f=cuenta[p];
        int k=v/2;
        bool elegido=(v&1) ? (k%8==3 || k%8==5 || k%8==7) :
            (!k || (k%9!=2 && (k%8==1 || k%8==5 || k%8==7)));
        if (elegido && !f[0]) f[0]=v+1;
        ++f[1];
        if (!(v&1)) ++f[2];
        if (v>=L) {
            if (!(v&1)) ++f[3];
            if (elegido) ++f[4+v%2];
        }
    }
    std::string nombre=(extra ? "plazo" : "base")+sufijo;
    std::ofstream salida(ruta+"cruce"+nombre);
    for (auto [p,f]:cuenta) {
        salida<<p<<" "<<f[0]-1;
        for (int i=1;i<6;++i) salida<<" "<<f[i];
        salida<<"\n";
    }
    salida.close();
    if (!salida) throw std::runtime_error("recuento");
    if (extra) return 0;
    std::ifstream entrada(ruta+"consultas"+sufijo);
    std::ofstream respuesta(ruta+"respuestas"+sufijo);
    Entero x;
    while (entrada>>x) {
        int v=c.tomar(x,-1);
        respuesta<<x<<" "<<(v<0 ? -1 : c.raiz(v))<<"\n";
    }
    respuesta.close();
    if (!entrada.eof() || !respuesta) throw std::runtime_error("consultas");
}
