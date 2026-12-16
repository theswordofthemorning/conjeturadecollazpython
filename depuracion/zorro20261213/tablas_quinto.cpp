// Búsqueda determinista. La prueba usa las desigualdades que comprueba
// comprobar_quinto.py por separado, sin depender de la convergencia.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Entero = std::int64_t;
using Tabla = std::vector<Entero>;
constexpr int modulo = 2048, periodo = 512, ternario = 531441;
constexpr Entero unidad = 100000000;

void guardar(const Tabla& tabla, const std::string& nombre) {
    std::ofstream salida(nombre, std::ios::binary);
    salida.write(reinterpret_cast<const char*>(tabla.data()),
                 tabla.size()*sizeof(Entero));
    if (!salida) throw std::runtime_error("No se pudo escribir " + nombre);
}

Tabla binaria(int vueltas) {
    Tabla u(periodo*modulo), altos(periodo*modulo/2);
    std::vector<int> potencia(periodo, 1);
    for (int j = 1; j < periodo; ++j)
        potencia[j] = (3*potencia[j-1]) % modulo;
    for (int j = 0; j < periodo; ++j) {
        int e = j ? __builtin_ctz(potencia[j]-1) : 11;
        for (int a = 0; a < modulo; a += 2)
            u[j*modulo+a] = (e+3)*unidad;
    }
    for (int n = 0; n < vueltas; ++n) {
        for (int j = 0; j < periodo; ++j)
            for (int b = 0; b < modulo/2; ++b)
                altos[j*modulo/2+b] = std::max(u[j*modulo+b], u[j*modulo+b+modulo/2]);
        auto techo = [&](int j, int doble) {
            return altos[j*modulo/2 + ((doble+modulo)%modulo)/2];
        };
        // Se reserva el nivel 0 (mod 512) para el cálculo por valoración.
        for (int j = 1; j < periodo; ++j) {
            int mas = (j+1)%periodo, menos = j-1;
            Entero maximo = -1000*unidad;
            for (int a = 0; a < modulo; ++a) {
                Entero valor;
                if (a%2 == 0) {
                    valor = unidad + (2*techo(j,a)+techo(j,3*a+1-potencia[j]))/3;
                } else {
                    valor = unidad + (2*techo(mas,3*a+1)+techo(menos,a-potencia[menos]))/3;
                    maximo = std::max(maximo, valor);
                }
                if (valor < -100*unidad || valor > 100*unidad)
                    throw std::runtime_error("Iteración binaria fuera de rango");
                u[j*modulo+a] = valor;
            }
            for (int a = 1; a < modulo; a += 2)
                u[j*modulo+a] -= maximo;
        }
    }
    return u;
}

Tabla inversa(int vueltas) {
    Tabla v(ternario, unidad), nueva(ternario);
    for (int a = 0; a < ternario; a += 3) v[a] = 0;
    for (int n = 0; n < vueltas; ++n) {
        for (int a = 0; a < ternario; ++a) {
            Entero suma = 71*v[(2*a)%ternario];
            if (a%3 == 2) {
                int b = (2*a-1)/3, t = ternario/3;
                suma += 87*std::max({v[b], v[b+t], v[(b+2*t)%ternario]});
            }
            nueva[a] = suma/100;
            if (nueva[a] > 10000000000000LL)
                throw std::runtime_error("Iteración ternaria fuera de rango");
        }
        v.swap(nueva);
    }
    return v;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Uso: tablas vueltas_binarias vueltas_ternarias binaria.dat ternaria.dat\n";
        return 1;
    }
    guardar(binaria(std::stoi(argv[1])), argv[3]);
    guardar(inversa(std::stoi(argv[2])), argv[4]);
}
