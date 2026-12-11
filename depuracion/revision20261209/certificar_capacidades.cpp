// Cotas diádicas para las salidas del nivel cero en el núcleo de Leen.
// Compilar con c++ -std=c++17 -O3. Los parámetros del certificado son fijos.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Entero = std::int64_t;
using Peso = std::uint32_t;
constexpr Peso unidad = 1u << 20;
constexpr int pendiente = 64;
constexpr int precision_raiz = 256;
constexpr int intercepto = 28;
constexpr int minimo_propuesto = 3;

struct Estado {
    int nivel;
    Entero resto;
};

struct Arista {
    int primero, segundo;
    Peso terminal_inferior, terminal_superior;
};

Entero raiz_entera(Entero n) {
    if (n <= 1) return n;
    Entero x = n;
    for (;;) {
        Entero y = (x + n / x) / 2;
        if (y >= x) return x;
        x = y;
    }
}

std::pair<Estado, Estado> hijos(Estado estado, Entero tres) {
    auto [s, d] = estado;
    if (d % 2 == 0) return {{s, d/2}, {s, (3*d+1-tres)/2}};
    if (s == 0) return {{1, (3*d+1)/2}, {1, (1-3*d)/2}};
    return {{s+1, (3*d+1)/2}, {s-1, (d-tres/3)/2}};
}

Peso suelo(Estado e) {
    if (e.nivel == 0 && e.resto == 0) return 0;
    const Peso minimo = minimo_propuesto*unidad;
    if (e.nivel == 0) return minimo + 4*unidad/3;
    if (e.nivel == 1 && e.resto % 2 && e.resto != 1) return minimo + 2*unidad/3;
    return minimo;
}

Peso techo(Estado e, Entero tres) {
    if (e.nivel == 0 && e.resto == 0) return 0;
    Entero numerador = (4*tres + std::abs(e.resto))*precision_raiz*precision_raiz;
    Entero k = raiz_entera(numerador/tres);
    if (k*k*tres < numerador) ++k;
    Entero coste_retorno = std::min(17*e.nivel, 167);
    Entero total = intercepto*unidad + (unidad/pendiente)*coste_retorno
                   + (unidad/(pendiente*precision_raiz))*k;
    if (total >= 40*unidad) throw std::overflow_error("Fuera del intervalo de pesos verificado");
    return static_cast<Peso>(total);
}

int certificar(bool completo) {
    const int niveles = completo ? 11 : 4;
    const int radio = completo ? 131072 : 128;
    const int pasos = completo ? 512 : 12;
    const int compacta = completo ? 54000 : 64;
    const int ancho = 2*radio+1;
    const int cantidad = 1+(niveles+1)*ancho;
    std::vector<Entero> potencias(niveles+2, 1);
    for (int s=1; s<=niveles+1; ++s) potencias[s] = 3*potencias[s-1];
    auto indice = [&](Estado e) -> int {
        if (e.nivel > niveles || std::abs(e.resto) > radio) return 0;
        return 1 + e.nivel*ancho + static_cast<int>(e.resto) + radio;
    };

    std::vector<Arista> grafo(cantidad);
    std::vector<Peso> inferior(cantidad), superior(cantidad), parada_inf(cantidad), parada_sup(cantidad);
    for (int s=0; s<=niveles; ++s) {
        for (int d=-radio; d<=radio; ++d) {
            Estado e{s,d};
            int i = indice(e);
            auto [a,b] = hijos(e,potencias[s]);
            auto &arista = grafo[i];
            arista.primero = indice(a);
            arista.segundo = indice(b);
            for (Estado hijo : {a,b}) {
                if (indice(hijo) == 0) {
                    arista.terminal_inferior += suelo(hijo);
                    arista.terminal_superior += techo(hijo,potencias[hijo.nivel]);
                }
            }
            inferior[i] = parada_inf[i] = suelo(e);
            superior[i] = parada_sup[i] = techo(e,potencias[s]);
        }
    }

    // La celda cero aporta cero en ambas tablas. El valor de cada salida
    // de la caja ya está evaluado en el estado real del hijo de esa arista.
    std::vector<Peso> nueva_inf(cantidad), nueva_sup(cantidad);
    Entero exceso_maximo = -static_cast<Entero>(unidad)*intercepto;
    int peor_resto = 0;
    Peso forzado_minimo = 0;
    for (int t=1; t<=pasos; ++t) {
        for (int i=1; i<cantidad; ++i) {
            const auto &arista = grafo[i];
            int d = i-1-radio;  // Sólo se usa como resto en el nivel cero.
            Peso premio = (i<=ancho && d%2) ? unidad : 0;
            // En ambos perfiles los techos son menores que 40 unidades;
            // la suma de dos hijos y el bit de redondeo caben en uint32.
            Peso abajo = premio + (inferior[arista.primero]+inferior[arista.segundo]
                                   +arista.terminal_inferior)/2;
            Peso arriba = premio + (superior[arista.primero]+superior[arista.segundo]
                                    +arista.terminal_superior+1)/2;
            nueva_inf[i] = std::max(parada_inf[i], abajo);
            nueva_sup[i] = std::min(parada_sup[i], arriba);
            if (t != pasos) continue;
            if (i == indice({1,1})) forzado_minimo = abajo;
            if (i<=ancho && d%2 && std::abs(d)<=compacta) {
                Entero raiz = raiz_entera((4ll+std::abs(d))*precision_raiz*precision_raiz);
                Entero admisible = intercepto*unidad + (unidad/(pendiente*precision_raiz))*raiz;
                Entero exceso = static_cast<Entero>(arriba)-admisible;
                if (exceso > exceso_maximo) {
                    exceso_maximo = exceso;
                    peor_resto = d;
                }
            }
        }
        inferior.swap(nueva_inf);
        superior.swap(nueva_sup);
    }
    std::cout << "unidad " << unidad << "\ncaja " << niveles << " " << radio << " " << pasos
              << "\ncompacta " << compacta << "\nexceso_y_resto " << exceso_maximo << " " << peor_resto
              << "\nminimo_forzado " << forzado_minimo << "\n";
    for (Estado e : std::array<Estado,4>{{{0,1},{1,1},{2,1},{2,-1}}}) {
        int i = indice(e);
        std::cout << "salidas " << e.nivel << " " << e.resto << " "
                  << inferior[i] << " " << superior[i] << "\n";
    }
    if (completo && (exceso_maximo>0 || forzado_minimo<minimo_propuesto*unidad))
        throw std::runtime_error("El cálculo no certifica las barreras propuestas");
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "completo" && std::string(argv[1]) != "miniatura")) {
        std::cerr << "Uso: certificar_capacidades {completo|miniatura}\n";
        return 2;
    }
    return certificar(std::string(argv[1]) == "completo");
}
