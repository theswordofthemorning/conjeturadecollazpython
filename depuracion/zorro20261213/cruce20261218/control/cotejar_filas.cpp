// Recuento por bloques de inversas terminado en impar. No se recompila
// ni se lee el recorrido binario que escogió las progresiones.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>

using namespace std;
using N = uint64_t;
using Z = __uint128_t;
constexpr N modulo = 589824ULL*2048;
constexpr int borde = 41;

struct Rama { int r; N z; };
struct Datos {
    N completa[15]{}, frontera[22]{}, fuera[22]{}, tres[22]{1};
    vector<Rama> ramas{{0,1}};

    explicit Datos(const char *ruta) {
        ifstream f(ruta);
        char tipo;
        int i;
        N n;
        while (f >> tipo >> i >> n) {
            if (tipo == 'c') {assert(4 <= i && i <= 14); completa[i] = n;}
            if (tipo == 'f') {assert(1 <= i && i <= 21); frontera[i] = n;}
            if (tipo == 'a') {assert(i == 20 || i == 21); fuera[i] = n;}
        }
        for (int j=1; j<=21; ++j) tres[j] = tres[j-1]*3;
        // Fila negativa por primera llegada hacia delante con F.
        // Cada par divide por 2. Un impar por encima de 1 crece.
        for (N z=3; z<(1ULL<<20); z+=2) {
            N y = z;
            int r = 0;
            while (1 < y && r <= 20 && (y<<r) <= (1ULL<<20)) {
                if (y%2 == 0) {++r; y /= 2;}
                else y = (3*y-1)/2;
            }
            if (y == 1 && r <= 20) ramas.push_back({r,z});
        }
        assert(ramas.size() == 1676);
    }

    // Una llamada por cada inicio de bloque. Se paga además la salida
    // por sólo pares hasta j+e=41 siempre que todavía sea una unidad.
    N cargar(N n, Z y, int e, int j, N &nodos) const {
        ++nodos;
        assert(y >= n && j+e < borde && y < (Z(1)<<78));
        assert((tres[e]<<j) >= modulo);
        if (e == 0) {
            assert(31 <= j && j <= 40);
            return completa[j-27];
        }
        if (y%3 == 0) return 0;
        N coste = frontera[e];
        for (int b=(y%3 == 2 ? 1 : 2); b <= borde-j-e; b+=2) {
            assert(((y<<b)-1)%3 == 0);
            coste += cargar(n,((y<<b)-1)/3,e-1,j+b,nodos);
        }
        return coste;
    }

    N estimar(N n, N y, int e, N &nodos) const {
        N suma = fuera[e];
        for (auto [r,z] : ramas) {
            if (r+e < borde) suma += cargar(n,(Z(y+1)<<r)-z,e,r,nodos);
        }
        return suma;
    }
};

struct Entrada { N r,b,x,c,d; };

int main(int argc, char **argv) {
    if (argc != 4) {
        cerr << "Uso: cotejar_filas pesos27.txt familias.csv hilos\n";
        return 1;
    }
    Datos tabla(argv[1]);
    ifstream f(argv[2]);
    string s;
    getline(f,s);
    assert(s == "padre,b,X,centro,derecho");
    vector<Entrada> filas;
    for (N r,b,x,c,d; f >> r; ) {
        char u,v,w,z;
        f >> u >> b >> v >> x >> w >> c >> z >> d;
        assert(f && u == ',' && v == ',' && w == ',' && z == ',');
        filas.push_back({r,b,x,c,d});
    }
    assert(f.eof() && !filas.empty());
    int hilos = stoi(argv[3]);
    assert(hilos > 0 && hilos <= 64);
    N nodos = 0;
    #pragma omp parallel for schedule(dynamic,100) num_threads(hilos) reduction(+:nodos)
    for (int i=0; i<int(filas.size()); ++i) {
        auto [r,b,x,c,d] = filas[i];
        // El coeficiente y la constante de la palabra de 27 paridades
        // se forman por separado y se cotejan con el sitio informado.
        N n = r+589824*b;
        Z pendiente = 1, constante = 0;
        for (int j=0; j<27; ++j) {
            if (((pendiente*n+constante)>>j)%2) {
                pendiente *= 3;
                constante = 3*constante+(1ULL<<j);
            }
        }
        assert(pendiente == tabla.tres[18] && pendiente*n+constante == Z(x)<<27);
        assert(x%3 == 2 && 8*n <= 9*(x/3) && x/3 < n);
        assert(c == tabla.estimar(n,x,20,nodos));
        assert(d == tabla.estimar(n,3*x+2,21,nodos));
        if (i%100000 == 0) cerr << i << endl;
    }
    cout << filas.size() << " filas y " << nodos << " bloques verificados\n";
}
