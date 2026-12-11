// C++17. Transporte de las dos masas firmadas en capas de tiempo físico.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Entero = std::int64_t;

struct Estado {
    std::int32_t nivel, distancia, hijo0 = -1, hijo1 = -1;
};

struct Perfil {
    int pasos, nivel, radio, normal;
    Entero escala;
};

struct Transporte {
    Perfil perfil;
    std::vector<Entero> potencias, masa, siguiente, saldo, minimo, maximo;
    std::vector<Estado> estados;
    std::vector<unsigned char> visto;
    std::vector<int> activos, llegadas;
    std::unordered_map<Entero, int> indice;
    Entero recompensa = 0, suma_saldo = 0, suma_minimo = 0, suma_maximo = 0;

    explicit Transporte(Perfil datos) : perfil(datos), potencias(datos.nivel + 2, 1) {
        for (std::size_t j = 1; j < potencias.size(); ++j)
            potencias[j] = 3 * potencias[j - 1];
        int impar = identificar(2, -1);
        int par = identificar(2, 1);
        masa[impar] = perfil.escala;
        masa[par] = -perfil.escala;
        activos = {impar, par};
    }

    int identificar(int nivel, Entero distancia) {
        if (nivel == 0) distancia = std::abs(distancia);
        if (distancia < std::numeric_limits<std::int32_t>::min() ||
            distancia > std::numeric_limits<std::int32_t>::max())
            throw std::overflow_error("distancia fuera de formato");
        Entero clave = (Entero(nivel) << 34) + (Entero(1) << 32) + distancia;
        auto [it, nuevo] = indice.try_emplace(clave, static_cast<int>(estados.size()));
        if (nuevo) {
            estados.push_back({nivel, static_cast<std::int32_t>(distancia)});
            masa.push_back(0);
            siguiente.push_back(0);
            saldo.push_back(0);
            minimo.push_back(0);
            maximo.push_back(0);
            visto.push_back(0);
        }
        return it->second;
    }

    void preparar_hijos(int i) {
        Estado e = estados[i];
        if (e.hijo0 >= 0) return;
        int s = e.nivel;
        Entero d = e.distancia;
        int a, b;
        if (d % 2 == 0) {
            a = identificar(s, d / 2);
            b = identificar(s, (3 * d + 1 - potencias[s]) / 2);
        } else {
            a = identificar(s + 1, (3 * d + 1) / 2);
            b = s == 0 ? identificar(1, (1 - 3 * d) / 2)
                       : identificar(s - 1, (d - potencias[s - 1]) / 2);
        }
        estados[i].hijo0 = a;
        estados[i].hijo1 = b;
    }

    void reservar(int i, Entero cantidad) {
        if (cantidad == 0) return;
        saldo[i] += cantidad;
        suma_saldo += cantidad;
        if (saldo[i] < minimo[i]) {
            suma_minimo += saldo[i] - minimo[i];
            minimo[i] = saldo[i];
        }
        if (saldo[i] > maximo[i]) {
            suma_maximo += saldo[i] - maximo[i];
            maximo[i] = saldo[i];
        }
    }

    void paso(int t) {
        for (int i : activos) {
            Entero valor = masa[i];
            masa[i] = 0;
            Entero mitad = valor / 2;
            reservar(i, valor - 2 * mitad);
            if (mitad == 0) continue;
            preparar_hijos(i);
            Estado e = estados[i];
            if (e.nivel == 0 && e.distancia % 2 != 0)
                recompensa += 2 * mitad;
            for (int hijo : {e.hijo0, e.hijo1}) {
                if (!visto[hijo]) {
                    visto[hijo] = 1;
                    llegadas.push_back(hijo);
                }
                siguiente[hijo] += mitad;
            }
        }
        activos.clear();
        Entero suma_activa = 0;
        for (int i : llegadas) {
            visto[i] = 0;
            Entero valor = siguiente[i];
            siguiente[i] = 0;
            Estado e = estados[i];
            if (valor == 0 || (e.nivel == 0 && e.distancia == 0)) continue;
            if (e.nivel > perfil.nivel || std::abs(e.distancia) > perfil.radio ||
                std::abs(e.distancia) > perfil.normal * potencias[e.nivel]) {
                reservar(i, valor);
            } else {
                activos.push_back(i);
                masa[i] = valor;
                suma_activa += valor;
            }
        }
        llegadas.clear();
        std::cout << t << ' ' << suma_activa + suma_saldo - suma_maximo << ' '
                  << suma_activa + suma_saldo - suma_minimo << ' '
                  << recompensa + 32 * suma_minimo << ' '
                  << recompensa + 32 * suma_maximo << '\n';
    }

    void cerrar() {
        for (int i : activos) reservar(i, masa[i]);
        Entero niveles_positivos = 0, altura_negativa = 0, masa_negativa = 0;
        for (std::size_t i = 0; i < estados.size(); ++i) {
            int s = estados[i].nivel;
            Entero negativo = maximo[i] - saldo[i];
            niveles_positivos += s * maximo[i];
            altura_negativa += (s + 32) * negativo;
            masa_negativa += negativo;
        }
        std::cout << "cierre " << niveles_positivos << ' ' << altura_negativa << ' '
                  << masa_negativa << ' ' << recompensa + 32 * suma_minimo << ' '
                  << recompensa + 32 * suma_maximo << '\n';
    }

    void guardar_tabla(const char* ruta) const {
        static_assert(sizeof(Estado) == 4 * sizeof(std::int32_t));
        std::ofstream archivo(ruta, std::ios::binary);
        archivo.write(reinterpret_cast<const char*>(estados.data()),
                      static_cast<std::streamsize>(estados.size() * sizeof(Estado)));
        archivo.close();
        if (!archivo) throw std::runtime_error("no se pudo escribir la tabla");
    }
};

int main(int argc, char** argv) {
    if ((argc != 2 && argc != 3) ||
        (std::string(argv[1]) != "completo" && std::string(argv[1]) != "miniatura")) {
        std::cerr << "Uso: certificar_relojes {completo|miniatura} [tabla-binaria]\n";
        return 2;
    }
    Perfil perfil = std::string(argv[1]) == "completo"
        ? Perfil{300, 18, 12000000, 512, Entero(1) << 34}
        : Perfil{24, 4, 12, 8, Entero(1) << 10};
    Transporte cadena(perfil);
    std::cout << "escala " << perfil.escala << '\n';
    for (int t = 1; t <= perfil.pasos; ++t) cadena.paso(t);
    cadena.cerrar();
    if (argc == 3) cadena.guardar_tabla(argv[2]);
}
