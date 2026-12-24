// Codex B. En el mapa S de signo menos, un mínimo de ciclo no puede
// bajar de su valor inicial. Se comprueba el primer descenso o retorno
// de todos los enteros entre 1 y el límite inclusive.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>

using Natural = std::uint64_t;
using Grande = __uint128_t;

Natural numero(std::string_view texto) {
    Natural n = 0;
    const auto fin = texto.data() + texto.size();
    auto [p, codigo] = std::from_chars(texto.data(), fin, n);
    if (codigo != std::errc{} || p != fin || !n || n > (Natural{1} << 42))
        throw std::invalid_argument("Parámetro fuera de 1 a 2^42");
    return n;
}

std::string decimal(Grande n) {
    if (!n) return "0";
    std::string s;
    while (n) {
        s.push_back(char('0' + n % 10));
        n /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

template <typename T>
T paso(T x) {
    if (!(x & 1)) return x / 2;
    if (x > std::numeric_limits<T>::max() / 3)
        throw std::overflow_error("No cabe 3x");
    return (3 * x - 1) / 2;
}

int main(int argc, char **argv) {
    if (argc != 3) throw std::invalid_argument("Uso: programa limite pasos");
    const Natural n = numero(argv[1]), techo = numero(argv[2]);
    Natural retornos = 0, maximo = 0, largo = 0, grande = 0, desbordes = 0;
    Grande pico = 0, total = 0;
    std::cout << "limite " << n << " pasos " << techo << '\n';
    // Los pares bajan de inmediato, con máximo en la entrada.
    total = n / 2;
    for (Natural i = 1; i <= n; i += 2) {
        Natural x = i, j = 0, cota = i;
        do {
            if (x > std::numeric_limits<Natural>::max() / 3 && (x & 1)) break;
            x = paso(x);
            cota = std::max(cota, x);
            ++j;
        } while (x > i && j < techo);
        Grande y = x, altura = cota;
        if (y > i) {
            ++desbordes;
            while (y > i && j < techo) {
                y = paso(y);
                altura = std::max(altura, y);
                ++j;
            }
        }
        if (y > i) {
            std::cerr << "Pendiente " << i << " en " << decimal(y) << '\n';
            return 2;
        }
        if (y == i) {
            ++retornos;
            std::cout << "ciclo " << i << " " << j;
            for (Natural b = 0; b < j; ++b) {
                std::cout << " " << decimal(y);
                y = paso(y);
            }
            std::cout << '\n';
        }
        total += j;
        if (j > maximo) {
            maximo = j;
            largo = i;
        }
        if (altura > pico) {
            pico = altura;
            grande = i;
        }
    }
    if (n > pico) {
        pico = n;
        grande = n;
    }
    std::cout << "maximo_pasos " << maximo << " inicio " << largo << '\n'
              << "valor_maximo " << decimal(pico) << " inicio " << grande << '\n'
              << "pasos " << decimal(total) << " con_128_bits " << desbordes << '\n'
              << "ciclos " << retornos << " descensos " << n-retornos << '\n';
}
