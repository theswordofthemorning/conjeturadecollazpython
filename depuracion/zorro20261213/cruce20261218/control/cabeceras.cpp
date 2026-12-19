// Verificación exterior de las dos bases pequeñas de Full241 y Full935.
// Enumera las listas estrictamente decrecientes sin usar las tablas de Lean.
// Salida binaria temporal con un ejemplo por residuo ternario en cada base.
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;

struct Tabla {
    unsigned largo, marcas, modulo;
    vector<uint64_t> ejemplo;
    vector<unsigned> sumando;
    uint64_t listas = 0;

    Tabla(unsigned d, unsigned r, unsigned m)
        : largo(d), marcas(r), modulo(m), ejemplo(m), sumando(r*d) {
        unsigned inicio = 1;
        for (unsigned j=0; j<r; ++j) {
            unsigned x = inicio;
            for (unsigned i=0; i<d; ++i) {
                sumando[j*d+i] = x;
                x = (2*x)%modulo;
            }
            inicio = (inicio*3)%modulo;
        }
    }

    void recorrer(unsigned j, unsigned tope, unsigned valor, uint64_t codigo) {
        for (unsigned i=marcas-j-1; i<tope; ++i) {
            unsigned siguiente = valor + sumando[j*largo+i];
            if (siguiente >= modulo) siguiente -= modulo;
            uint64_t nuevo = codigo*256+i;
            if (j+1 == marcas) {
                ++listas;
                if (!ejemplo[siguiente]) ejemplo[siguiente] = nuevo;
            } else {
                recorrer(j+1, i, siguiente, nuevo);
            }
        }
    }

    void guardar(ofstream& f) {
        recorrer(0, largo, 0, 0);
        unsigned unidades = 0;
        for (unsigned i=0; i<modulo; ++i) {
            if ((i%3 != 0) != (ejemplo[i] != 0))
                throw runtime_error("No se obtuvo la cobertura unitaria esperada");
            if (i%3 != 0) ++unidades;
        }
        cout << "longitud " << largo << " marcas " << marcas << " módulo " << modulo
             << " listas " << listas << " unidades " << unidades << '\n';
        for (auto valor : ejemplo)
            for (int j=marcas-1; j>=0; --j)
                f.put(static_cast<char>((valor >> (8*j)) & 255));
        if (!f) throw runtime_error("Error al guardar la tabla");
    }
};

int main(int argc, char** argv) {
    if (argc != 2) {
        cerr << "Uso cabeceras SALIDA_TEMPORAL\n";
        return EXIT_FAILURE;
    }
    ofstream f(argv[1], ios::binary);
    Tabla(91,5,4782969).guardar(f);
    Tabla(250,4,14348907).guardar(f);
}
