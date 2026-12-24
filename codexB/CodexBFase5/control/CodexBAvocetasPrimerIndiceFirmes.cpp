// Contraste por origen y por primera pérdida de firmeza, sin poda por encuentros.
// Entrada de texto generada y comprobada con aritmética de precisión arbitraria.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using namespace std;
using N = uint64_t;
using I = uint32_t;
struct Escalon { I ultimo, fecha; };

int main() {
    ios::sync_with_stdio(false);
    I M, K, tramos, metas;
    if (!(cin >> M >> K >> tramos >> metas) || !M || M > (1U << 30)
            || !K || K > 4096 || !tramos || tramos > K || metas > M)
        throw invalid_argument("Cabecera");
    vector<I> umbral(K + 1);
    for (I j = 1; j <= K; ++j)
        if (!(cin >> umbral[j]) || umbral[j] > j)
            throw invalid_argument("Umbral");
    vector<Escalon> tabla(tramos);
    for (auto& e : tabla)
        if (!(cin >> e.ultimo >> e.fecha) || e.ultimo > M || e.fecha > K)
            throw invalid_argument("Intervalo");
    if (tabla.back().ultimo != M) throw invalid_argument("Último tramo");
    vector<N> objetivos(metas);
    vector<char> marca(1U << 18);
    for (auto& y : objetivos) {
        if (!(cin >> y)) throw invalid_argument("Destino");
        marca[y % marca.size()] = 1;
    }
    sort(objetivos.begin(), objetivos.end());
    I indice = 0;
    N normas = 0, pendientes = 0, transiciones = 0;
    for (I n = 1; n <= M + K / 3; ++n) {
        if (n <= M && tabla[indice].ultimo < n) ++indice;
        I plazo = n <= M ? tabla[indice].fecha : 0;
        N y = n;
        I w = 0;
        for (I k = 1; k <= K; ++k) {
            if (y % 2) {
                if (y > (numeric_limits<N>::max() - 1) / 3)
                    throw overflow_error("Paso impar");
                y += 2*y + 1;
                ++w;
            }
            y >>= 1;
            ++transiciones;
            if (w < umbral[k]) {
                if (k <= plazo) ++normas;
                break;
            }
            if (k == plazo) {
                ++pendientes;
                cout << "R " << n << " " << k << " " << y << " " << w << "\n";
            }
            if (marca[y % marca.size()] && binary_search(objetivos.begin(), objetivos.end(), y))
                cout << "A " << n << " " << k << " " << y << " " << w << "\n";
        }
    }
    cout << "C " << normas << " " << pendientes << " " << transiciones << "\n";
    return cout.good() ? 0 : 1;
}
