"""Pruebas con enteros para Entradas de Camaleonas. Se continúa tras el 1."""
import argparse
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import lcm


@lru_cache(maxsize=None)
def cotas_log(y, escala):
    potencia = y ** escala
    piso = potencia.bit_length() - 1
    return piso, piso + int(1 << piso != potencia)


def recorrido(x, n):
    valores = [x]
    for _ in range(n):
        y = valores[-1]
        valores.append((y + (2 * y + 1) * (y & 1)) >> 1)
    return valores


def optimos(xs, w, cuenta):
    # Se prueba cada posible último tramo por su congruencia, sin
    # comparar cadenas de paridades ni generar todas las particiones.
    n = len(xs) - 1
    comun = [0]
    for v in w:
        comun.append(comun[-1] + v)
    plano = [0] * (n + 1)
    pesado = [0] * (n + 1)
    maximos = [{} for _ in range(n + 1)]
    maximos[0][0] = 0
    formas = [1] + [0] * n
    for fin in range(1, n + 1):
        for a in range(fin):
            for h in range(1, fin - a + 1):
                r = fin - a - h
                if r:
                    delta = xs[a] - xs[a + h]
                    if not delta or delta % (1 << r):
                        continue
                    u = a if delta > 0 else a + h
                    assert xs[u] >= 1 << r
                    assert all((xs[j] - xs[j + h]) % 2 == 0 for j in range(a, a + r))
                    cuenta["mayor_primero" if delta > 0 else "mayor_segundo"] += 1
                ahorro = comun[fin] - comun[a + h]
                formas[fin] += formas[a]
                plano[fin] = max(plano[fin], plano[a] + r ** 2)
                pesado[fin] = max(pesado[fin], pesado[a] + ahorro ** 2)
                for m, valor in maximos[a].items():
                    maximos[fin][m + 1] = max(maximos[fin].get(m + 1, 0), valor + ahorro)
    cuenta["particiones"] += formas[n]
    return plano[n], pesado[n], maximos[n]


def verifica(x, n, d, cuenta, ejemplo=False):
    xs = recorrido(x, n)
    b = x.bit_length()
    l = lcm(*range(b, b + n + 1))
    w = [l // (b + t) for t in range(n + 1)]
    a, g = cotas_log(3, d)
    # a/d ≤ log₂ 3 ≤ g/d. Cada altura se encierra de la misma manera.
    z, y = zip(*(cotas_log(v + 1, d) for v in xs))
    u, s, maximos = optimos(xs, w, cuenta)
    j = sum(t + 1 for t in range(n) if xs[t] % 2)
    assert ((a + d) * d * u + 2 * a ** 2 * j + z[n] ** 2
            <= g * n * (2 * y[n] + d * n + g) + y[0] ** 2)
    for pesos, maximo in [([1] * (n + 1), u), (w, s)]:
        area = sum(y[t] * pesos[t] ** 2 for t in range(n))
        segundo = sum(v ** 2 for v in pesos[:-1])
        doble_caida = sum(z[t + 1] ** 2 * (pesos[t] ** 2 - pesos[t + 1] ** 2)
                          for t in range(n))
        salida = (z[n] * pesos[n]) ** 2
        bruto = g * (2 * area + (g - d) * segundo) + (y[0] * pesos[0]) ** 2
        neto = 2 * (bruto - salida) - doble_caida
        assert 2 * (a + d) * d * maximo <= neto
        if pesos is w:
            techo = Fraction(neto, 2 * (a + d) * d)
    masa = sum(w[:-1])
    prev = 2 * sum((xs[t].bit_length() - 1) * w[t] ** 2 for t in range(n))
    assert s <= prev
    cuenta["mejora"] += int(techo < prev)
    if len(set(xs[:-1])) == n:
        cuenta["sin_retorno"] += 1
        impares = sum(w[t] for t in range(n) if xs[t] % 2)
        assert area <= (g * impares - d * masa + 5 * d * l) * l
        for m, valor in maximos.items():
            if m * l <= 2 * masa and 2 * valor >= masa:
                assert 697 * masa <= 1000 * (impares + 4 * l)
                cuenta["casos_mitad"] += 1
        for c in [Fraction(0), Fraction(1, 10), Fraction(1, 2)]:
            # Comprobación de la desigualdad de frecuencia con dispersión.
            desvio = sum(max(0, z[t] * w[t] - c * d * l,
                              c * d * l - y[t] * w[t]) ** 2 * w[t] for t in range(n))
            valor = g * impares - d * masa + 5 * d * l
            assert valor >= 0
            assert ((a + d) * d * s + desvio / l + salida
                    <= 2 * (g - c * d) * valor * l + c ** 2 * d ** 2 * masa * l
                    + (2 * g * (g - d) + 2 * d ** 2) * l ** 2)
    if ejemplo:
        print("Caso", x, "n", n, "B", b, "salida", xs[-1], "J", j)
        print("Máx. suma de r²", u, "máx. suma de Rᵢ²", Fraction(s, l ** 2))
        for clave, valor in [("W", masa * l), ("techo anterior", prev),
                             ("techo corregido", techo), ("máximo exacto", s)]:
            print(clave, "en millonésimas por defecto", valor * 10 ** 6 // l ** 2)


def principal():
    analizador = argparse.ArgumentParser(description=__doc__)
    for nombre in ["longitud", "escala", "origen", "pasos"]:
        analizador.add_argument("--" + nombre, type=int, required=True)
    args = analizador.parse_args()
    if min(vars(args).values()) < 1 or not __debug__:
        analizador.error("Se requieren enteros positivos y aserciones activas")
    cuenta = Counter()
    for x in range(1, (1 << args.longitud) + 1):
        verifica(x, args.longitud, args.escala, cuenta)
    print("Longitud", args.longitud, "inicios", 1 << args.longitud, "escala", args.escala)
    for clave in sorted(cuenta):
        print(clave, cuenta[clave])
    verifica(args.origen, args.pasos, args.escala, Counter(), True)


if __name__ == "__main__":
    principal()
