// Ratón y Leonas. Se reutilizan los dos precios de Victus 3 y se
// recorren todas las clases binarias b permitidas por Tardio27.bien.
// prefijo.hpp es prefijos27.cpp de Victus 3 antes de "bool seleccionar".
#include "prefijo.hpp"
#include <omp.h>

int main(int argc, char **argv) {
    if (argc != 5) {
        cerr << "Uso: todas27 pesos27.txt padres.txt cantidad hilos\n";
        return 1;
    }
    Tabla tabla(argv[1]);
    ifstream f(argv[2]);
    int total = stoi(argv[3]), hilos = stoi(argv[4]);
    assert(total > 0 && hilos > 0 && hilos <= 64);
    vector<N> padres;
    string l;
    while (int(padres.size()) < total && getline(f,l)) padres.push_back(stoul(l));
    assert(int(padres.size()) == total);
    cout << "padre,b,X,centro,derecho\n";
    #pragma omp parallel for schedule(dynamic,1) num_threads(hilos) ordered
    for (int i=0; i<total; ++i) {
        N r = padres[i];
        ostringstream g;
        for (N b=2; b<2048; ++b) {
            N n = r+PASO*b, x = n;
            int w = 0;
            for (int j=0; j<27; ++j) {
                w += x%2;
                x = (x%2 ? 3*x+1 : x)/2;
            }
            if (w != 18 || x%3 != 2 || 9*(x/3) < 8*n || x/3 >= n) continue;
            Candidato c(tabla,n);
            N centro = c.sitio(x,20);
            if (centro >= limite) continue;
            N lado = c.sitio(3*x+2,21);
            if (centro+lado < limite) {
                g << r << ',' << b << ',' << x << ',' << centro << ',' << lado << '\n';
            }
        }
        #pragma omp ordered
        {
            cout << g.str();
            if (i%100 == 0) cerr << i << endl;
        }
    }
}
