// Dos motores históricos, con extensiones distintas para la red de salidas.
// Se compara para cada lado antiguo el mínimo elegido ANTIGUO, o 2L si falta.
#include "sumideros.hpp"
#include "contraste_sumideros.hpp"

using Lista = std::vector<int>;
enum Modo { BASE, SALIDAS, LIBRES, VISITAS, REPETIDAS, COMPLETA };

Lista por_hojas(int h, int H, Modo modo, const std::string &ruta) {
    int L=2<<h;
    Calculo red(h+1);
    std::unordered_set<N> reiniciados;
    for (int v=0; v<(modo==COMPLETA ? 4*L : 2*L); ++v) {
        N a=valor(v);
        int fin=H;
        if (modo!=BASE && modo!=COMPLETA) {
            N b=a;
            int d=0;
            do {
                b=t(b);
                ++d;
            } while (b%9!=2);
            // Los dos posibles índices de b son b/9 y, a veces, b/81.
            N k=b%81==20 ? b/81 : b/9;
            if (k>=N(L) && (modo==LIBRES || k<2*N(L))) fin+=d;
        }
        // El último reinicio cubre también el tramo que aportaban los anteriores.
        int tope=H;
        for (int i=0; i<=fin; ++i) {
            red.bajar(a);
            if ((modo==VISITAS || modo==REPETIDAS) && i<=tope && a%9==2) {
                N k=a%81==20 ? a/81 : a/9;
                if (k>=N(L) && k<2*N(L) && reiniciados.insert(a).second)
                    fin=std::max(fin,i+H);
            }
            if (modo==REPETIDAS) tope=fin;
            if (i<fin) a=t(a);
        }
    }
    red.resolver();
    for (int v=0; v<2*L; ++v) red.agregar(v);
    auto minimo=[&](N r) {
        int u=red.datos.at(r).primero;
        return u<0 ? 2*L : u;
    };
    Lista salida(2*L);
    for (int v=0; v<2*L; ++v) salida[v]=minimo(red.raiz(v));
    if (!ruta.empty()) {
        std::vector<N> terminales;
        for (const auto &par:red.datos) terminales.push_back(par.first);
        std::sort(terminales.begin(),terminales.end());
        std::ofstream hojas(ruta);
        for (N s:terminales) hojas<<s<<" "<<minimo(red.datos.at(s).raiz)<<"\n";
        hojas.close();
        if (!hojas) throw std::runtime_error("hojas");
    }
    return salida;
}

Lista por_nodos(int h, int H, Modo modo) {
    int L=2<<h;
    Comparar red(h+1);
    auto insertar=[&](Entero a,int v) {
        for (int i=0; i<=H; ++i) {
            red.recorrer<true>(a,v);
            if (i<H) a=paso(a);
        }
    };
    for (int v=0; v<2*L; ++v) insertar(inicio(v),v);
    if (modo==COMPLETA)
        for (int v=2*L; v<4*L; ++v) insertar(inicio(v),v);
    if (modo==SALIDAS || modo==LIBRES || modo==VISITAS || modo==REPETIDAS) {
        std::unordered_set<Entero> nuevos;
        Lista cola;
        auto incluir=[&](Entero a,int v) {
            Entero j=a/9;
            Entero c=j%9==2 ? 2*(j/9)+1 : 2*j;
            if (c<2*Entero(L) || (modo!=LIBRES && c>=4*Entero(L))) return;
            if (nuevos.insert(j).second) {
                if (modo==LIBRES) insertar(a,v);
                else cola.push_back(static_cast<int>(c));
            }
        };
        for (int v=0; v<2*L; ++v) {
            Entero a=paso(inicio(v));
            while (a%9!=2) a=paso(a);
            incluir(a,v);
        }
        auto visitar=[&](int v) {
            Entero a=inicio(v);
            for (int i=1; i<=H; ++i) {
                a=paso(a);
                if (a%9==2) incluir(a,v);
            }
        };
        if (modo==VISITAS || modo==REPETIDAS)
            for (int v=0; v<2*L; ++v) visitar(v);
        for (std::size_t i=0; i<cola.size(); ++i) {
            int v=cola[i];
            insertar(inicio(v),v);
            if (modo==REPETIDAS) visitar(v);
        }
    }
    Lista minimos(4*L,2*L), salida(2*L);
    for (int l=0; l<9*L; ++l) {
        if (l && (!(l&1) || l%8==3)) continue;
        int v=l%9==2 ? 2*(l/9)+1 : 2*l;
        if (v>=2*L) continue;
        int r=red.raiz(v);
        minimos[r]=std::min(minimos[r],v);
    }
    for (int v=0; v<2*L; ++v) salida[v]=minimos[red.raiz(v)];
    return salida;
}

int main(int argc,char **argv) {
    if (argc!=3) throw std::invalid_argument("altura directorio");
    int h=std::stoi(argv[1]);
    if (h<13 || h>20) throw std::invalid_argument("altura");
    int L=2<<h, H=6*h/5, K=6*(h+1)/5;
    std::string prefijo=std::string(argv[2])+"/"+std::to_string(h);
    auto cotejar=[&](int plazo,Modo modo) {
        auto a=por_hojas(h,plazo,modo,modo==BASE && plazo==H ? prefijo+".hojas" : "");
        auto b=por_nodos(h,plazo,modo);
        if (a!=b) throw std::logic_error("motores distintos");
        return a;
    };
    auto base=cotejar(H,BASE);
    auto salidas=cotejar(H,SALIDAS);
    auto libres=cotejar(H,LIBRES);
    auto visitas=cotejar(H,VISITAS);
    auto repetidas=cotejar(H,REPETIDAS);
    auto altura=cotejar(H,COMPLETA);
    auto reloj=cotejar(K,BASE);
    auto ambos=cotejar(K,COMPLETA);
    std::ofstream tabla(prefijo+".lados");
    int cantidad=0;
    for (int v=0; v<2*L; ++v) {
        if (base[v]<salidas[v] || salidas[v]<libres[v] || salidas[v]<visitas[v] ||
            visitas[v]<repetidas[v] || repetidas[v]<altura[v] || libres[v]>reloj[v] ||
            base[v]<reloj[v] || reloj[v]<ambos[v] || altura[v]<ambos[v])
            throw std::logic_error("pérdida de un enlace");
        if (base[v]<L || base[v]==2*L) continue;
        tabla<<v<<" "<<base[v]<<" "<<salidas[v]<<" "<<libres[v]<<" "<<altura[v]
             <<" "<<reloj[v]<<" "<<ambos[v]<<" "<<visitas[v]<<" "<<repetidas[v]<<"\n";
        ++cantidad;
    }
    tabla.close();
    if (!tabla) throw std::runtime_error("tabla");
    std::cout<<h<<" "<<H<<" "<<K<<" "<<cantidad<<"\n";
}
