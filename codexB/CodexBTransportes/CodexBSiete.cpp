// Codex B. Todos los pases directos a fecha 16+g, con u=2.
// Dominio hasta g=7. Los cálculos usan enteros sin signo de 64 bits.
#include <cassert>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using N = std::uint64_t;
using namespace std;

bool admite(N x, N paso, N y, N m, int impares) {
    if (m < paso || (m == paso && y < x)) return true;
    // Tras agotar todos los impares y sin otra duplicación,
    // el paso mínimo es 2^impares * m / 3^impares.
    N minimo = m;
    for (int i = 0; i < impares; i++) {
        assert(minimo%3 == 0);
        minimo = 2*(minimo/3);
    }
    if (minimo > paso) return false;
    if (impares && y%3 == 2 && admite(x,paso,(2*y-1)/3,2*(m/3),impares-1))
        return true;
    if (2*minimo <= paso && admite(x,paso,2*y,2*m,impares)) return true;
    return false;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    ifstream fichero(argv[1]);
    map<int,vector<N>> padres;
    for (string fila; getline(fichero,fila);) {
        istringstream entrada(fila);
        N x;
        entrada >> x;
        assert(entrada && x>1 && x<589824);
        padres[x%65536].push_back(x);
    }
    assert(padres.size()==1360);
    cout << "g grupos todos ninguno separados\n";
    int total = 0;
    for (int g = 0; g <= 7; g++) {
        int todos = 0, ninguno = 0, separados = 0;
        int J = 16+g;
        N paso = N(9)<<J;
        for (auto &[h, lista]: padres) {
            assert(lista.size()==5);
            vector<array<int,5>> conjuntos(1<<g);
            vector<array<N,5>> valores(1<<g);
            for (int i = 0; i<5; i++) {
                set<N> vistos;
                for (int t=0; t<(1<<g); t++) {
                    N x = lista[i]+589824*t;
                    N indice = (x>>16) % (1<<g);
                    assert(vistos.insert(indice).second);
                    N z = x, m = 9;
                    int p = 2;
                    for (int j = 0; j<J; j++) {
                        if (z%2 == 0) z /= 2;
                        else { z = (3*z+1)/2; m *= 3; ++p; }
                    }
                    assert(x < paso && z < m && p <= 25);
                    conjuntos[indice][i] = admite(x,paso,z,m,p);
                    valores[indice][i] = x;
                }
            }
            for (int q=0; q<(1<<g); q++) {
                int suma = 0;
                for(int a:conjuntos[q]) suma += a;
                if(suma==0) ++ninguno;
                else if(suma==5) ++todos;
                else {
                    ++separados;
                    cout << "separacion g " << g << " cabecera " << h << " resto " << q << '\n';
                    for(int i=0; i<5; i++) {
                        N x = valores[q][i];
                        cout << lista[i] << ' ' << x/589824 << ' ' << x << ' ' << conjuntos[q][i] << '\n';
                    }
                }
            }
        }
        total += separados;
        assert(todos+ninguno+separados == (1360<<g));
        assert(separados == (g==7 ? 1 : 0));
        cout << g << ' ' << (1360<<g) << ' ' << todos << ' ' << ninguno << ' ' << separados << '\n';
    }
    assert(total==1);
}
