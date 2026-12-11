// Censo de clases enteras que siguen sin descenso real. Mapa abreviado.
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Entero = std::int64_t;

struct Fila {
    Entero supervivientes = 0;
    Entero encuentro = 0;
    Entero ejemplo = 0;
};

Entero paso(Entero x) {
    return x % 2 == 0 ? x / 2 : (3*x + 1) / 2;
}

using Ancho = __int128_t;

struct Prefijo {
    Entero x, u, v, a, b;
};

struct Censo {
    std::array<Prefijo,38> historia;
    std::vector<Fila> filas;
    std::map<Ancho,int> individuales;
};

// Resuelve u+p q = v+h q sobre los enteros q>=0 de esta clase.
void comparar(Censo& censo, int j, Entero m, Entero u, Entero p, Entero v, Entero h) {
    if (p == h) return;  // Las coincidencias idénticas ya se cuentan por clases.
    const Entero diferencia = v-u, divisor = p-h;
    if (diferencia % divisor != 0) return;
    const Entero q = diferencia/divisor;
    if (q < 0) return;
    const Ancho candidato = m + (Ancho{9} << j)*q;
    auto [it, insertado] = censo.individuales.emplace(candidato,j);
    if (!insertado) it->second = std::min(it->second,j);
}

bool adicional(Ancho m, int signo, int j) {
    Ancho x = (m-signo)/9, y = m;
    int diferencia = 2;
    for (int i=0; i<j; ++i) {
        diferencia += static_cast<int>(y%2-x%2);
        y = y%2 ? (3*y+1)/2 : y/2;
        x = x%2 ? (3*x+1)/2 : x/2;
        if (y < m) return false;
    }
    return diferencia != 0 || x != y;
}

// En X = x + 2^j q los valores al tiempo j son u + a q y v + 9 b q.
// Elegir el bit inferior de q da exactamente los dos hijos.
void contar(int j, int plazo, int signo, Entero x, Entero u, Entero v,
            Entero a, Entero b, std::uint64_t posibles, Censo& censo) {
    const Entero periodo = Entero{1} << j;
    const Entero m = 9*x + signo;
    if (b < periodo) {
        if (v >= m) {
            throw std::runtime_error("Clase parcial por descenso: usar el verificador por intervalos.");
        }
        return;
    }
    auto& fila = censo.filas[j];
    censo.historia[j] = {x,u,v,a,b};
    const bool alcanza = u >= m || a > 9*periodo;
    if (alcanza) posibles |= std::uint64_t{1} << j;
    if (posibles) {
        for (int i=0; i<=j; ++i) {
            const auto& f = censo.historia[i];
            const Entero cola = (x-f.x) >> i, mult = Entero{1} << (j-i);
            if (alcanza)
                comparar(censo,j,m,u,a,f.v+9*f.b*cola,9*f.b*mult);
            if (i<j && (posibles & (std::uint64_t{1} << i)))
                comparar(censo,j,m,f.u+f.a*cola,f.a*mult,v,9*b);
        }
    }
    ++fila.supervivientes;
    if (a == 9*b && u == v) {
        ++fila.encuentro;
        if (fila.ejemplo == 0 || m < fila.ejemplo) fila.ejemplo = m;
    }
    if (j == plazo) return;
    for (int bit : {0,1}) {
        const Entero ux = u + bit*a;
        const Entero vm = v + bit*9*b;
        contar(j+1, plazo, signo, x + bit*periodo, paso(ux), paso(vm),
               a*(ux%2 == 0 ? 1 : 3), b*(vm%2 == 0 ? 1 : 3), posibles, censo);
    }
}

// Cotejo en TODAS las semillas m>=2, sin imponer una clase módulo nueve.
// La rama se elige aquí por la paridad de la imagen y se resuelve su bit.
void descenso_general(int j, int plazo, Entero m, Entero y, Entero a,
                      std::vector<Entero>& supervivientes) {
    const Entero periodo = Entero{1} << j;
    if (a < periodo) {
        if (y >= m) throw std::runtime_error("Clase parcial en el descenso general");
        return;
    }
    ++supervivientes[j];
    if (j == plazo) return;
    for (int impar : {0,1}) {
        const Entero bit = (impar + y%2)%2;
        const Entero entrada = y + bit*a;
        const Entero proxima = ((impar ? 3 : 1)*entrada+impar)/2;
        descenso_general(j+1,plazo,m+bit*periodo,proxima,(impar ? 3 : 1)*a,supervivientes);
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int plazo = std::stoi(argv[1]);
    // T^i(y)+1 <= (3/2)^i*(y+1). Para j<=37 y m_base<=9*2^j+1,
    // el numerador del último paso es <=18*3^37+4*(3/2)^37 < 2^63.
    // Las intersecciones aisladas y sus iterados usan 128 bits.
    if (plazo < 0 || plazo > 37) return 2;
    std::vector<Entero> generales(plazo+1);
    descenso_general(0,plazo,2,2,1,generales);
    for (int signo : {-1,1}) {
        Censo censo{};
        censo.filas.resize(plazo+1);
        contar(0, plazo, signo, 1, 1, 9 + signo, 1, 1, 0, censo);
        std::cout << "signo t vivos_por_descenso extra_encuentro sobreviven_ambos menor_ejemplo extras_libres_individuales\n";
        for (int j=0; j<=plazo; ++j) {
            const auto& f = censo.filas[j];
            if (generales[j] != f.supervivientes) return 1;
            Entero sueltos = 0;
            for (const auto& [m, primera] : censo.individuales)
                if (j>=primera && adicional(m,signo,j)) ++sueltos;
            std::cout << signo << ' ' << j << ' ' << f.supervivientes << ' ' << f.encuentro
                      << ' ' << f.supervivientes-f.encuentro << ' ' << f.ejemplo << ' ' << sueltos << '\n';
        }
    }
}
