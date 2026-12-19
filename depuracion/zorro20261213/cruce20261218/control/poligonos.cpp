// Control independiente de las tangentes. Los dos extremos de cada
// segmento se reconstruyen con binomios de GMP, sin usar cubeAdvance.
#include <gmpxx.h>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>

using Z = mpz_class;

Z potencia(const Z &a, int b) {
    Z k;
    mpz_pow_ui(k.get_mpz_t(), a.get_mpz_t(), b);
    return k;
}

Z combinaciones(int m, int i) {
    Z b;
    mpz_bin_uiui(b.get_mpz_t(), m, i);
    return b;
}

void verificar(int D, int s, int t) {
    const int m = D-91;
    const Z B = Z(1)<<m;
    Z x = 1, y = 0;
    for (int i=0; i<=8; ++i) y += combinaciones(m,i);
    for (int i=1; i<=m; ++i) {
        Z c = combinaciones(m,i), d = combinaciones(m,i+8), z;
        if ((s+t)*(B-y) <= s*(B-x) && (s+t)*(B-y-d) <= s*(B-x-c)) z = B;
        else {
            assert(c*y >= d*x);
            if (d == 0) z = x;
            else {
                z = (2*s*(c*y-d*x)+t*d)/(2*t*d);
                if (z < x) z = x;
                if (z > x+c) z = x+c;
            }
        }
        assert(z > 0 && z <= B);
        auto extremo = [&]() {
            // Para z=B se cancela B^t y se extrae la raíz (s+t)-ésima.
            if (z == B) return s*x+t*B <= (s+t)*y;
            return (potencia(s*x+t*z,s+t) << (m*t)) <= potencia((s+t)*y,s+t)*potencia(z,t);
        };
        assert(extremo());
        x += c;
        y += d;
        assert(extremo());
    }
    assert(x == B && y == B);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "Uso: poligonos poligonos.csv\n";
        return 1;
    }
    std::ifstream f(argv[1]);
    std::string titulo;
    std::getline(f,titulo);
    assert(titulo == "D,s,t");
    int total = 0;
    for (int j=183; j<=500; ++j) {
        int D,s,t;
        char a,b;
        f >> D >> a >> s >> b >> t;
        assert(f && D == j && a == ',' && b == ',' && s > 0 && t > 0 && s+t <= 550);
        verificar(D,s,t);
        total += D-91;
    }
    std::cout << "318 polígonos, " << total << " segmentos comprobados\n";
}
