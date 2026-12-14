"""Control independiente de palabras abiertas para T, también después de 1."""
import argparse
from collections import Counter
from fractions import Fraction
from math import lcm


def orbita(x, n):
    valores = [x]
    for _ in range(n):
        y = valores[-1]
        valores.append((3 * y + 1) // 2 if y % 2 else y // 2)
    return valores


def tabla(valores, b):
    n = len(valores) - 1
    denominador = lcm(*range(b, b + n))
    pesos = [denominador // (b + t) for t in range(n)]
    cargas = [(valores[t].bit_length() - 1) * pesos[t] ** 2 for t in range(n)]
    return denominador, pesos, cargas


def piezas(valores, b, cuenta):
    n = len(valores) - 1
    par = [v % 2 for v in valores[:-1]]
    opciones = [[] for _ in range(n)]
    den, pesos, cargas = tabla(valores, b)
    for a in range(n):
        for fin in range(a + 1, n + 1):
            palabra = par[a:fin]
            longitud = fin - a
            for h in range(1, longitud + 1):
                repetida = palabra[h:] == palabra[:longitud - h]
                if not repetida:
                    continue
                cuenta["periodos"] += 1
                r = longitud - h
                if r and valores[a] == valores[a + h]:
                    cuenta["retornos"] += 1
                    continue
                cuenta["abiertas"] += 1
                if r:
                    cuenta["con_comparacion"] += 1
                    cuenta["incompletas"] += int(r % h != 0)
                    delta = abs(valores[a] - valores[a + h])
                    assert delta > 0 and delta % (2 ** r) == 0
                    assert 2 ** longitud < 3 ** h * (valores[a] + 1)
                    assert all(valores[j] != valores[j + h] for j in range(a, fin - h))
                    u = a if valores[a] > valores[a + h] else a + h
                    assert all(valores[u + j].bit_length() - 1 >= r - j for j in range(r))
                    for d, e in [(1, 3), (3, 6), (5, 9), (12, 21)]:
                        assert 2 * 3 ** d <= 2 ** e
                        if e * h <= d * longitud:
                            cuenta["alturas"] += 1
                            assert 2 ** h < (valores[a] + 1) ** d
                ahorro = sum(pesos[a + h:fin])
                assert ahorro ** 2 + sum(w ** 2 for w in pesos[a + h:fin]) <= 2 * sum(cargas[a:fin])
                opciones[a].append((fin, h, ahorro))
                for i in range(a, fin):
                    for j in range(i + 1, fin + 1):
                        g = min(h, j - i)
                        assert par[i + g:j] == par[i:j - g]
                        assert g == j - i or valores[i] != valores[i + g]
                        cuenta["recortes"] += 1
    return opciones, den, pesos, sum(cargas)


def censo(n):
    cuenta = Counter()
    vistas = set()
    for x in range(1, 2 ** n + 1):
        valores = orbita(x, n)
        vistas.add(tuple(v % 2 for v in valores[:-1]))
        b = x.bit_length()
        opciones, den, pesos, energia = piezas(valores, b, cuenta)
        umbrales = []
        for d, k in [(2, 1), (3, 2), (2, 5), (5, 7)]:
            alta = sum(w for i, w in enumerate(pesos)
                       if 2 ** (b + i) < (valores[i] + 1) ** (d * (k + 1)))
            umbrales.append((d, k, alta))

        def visitar(i, m, total, guardado):
            if i == n:
                cuenta["particiones"] += 1
                assert guardado + total == den_total
                assert total ** 2 <= 2 * m * energia
                for d, k, alta in umbrales:
                    assert (d - 1) * k * total <= d * (m * den + k * alta)
                return
            for fin, h, ahorro in opciones[i]:
                visitar(fin, m + 1, total + ahorro, guardado + sum(pesos[i:i + h]))

        den_total = sum(pesos)
        visitar(0, 0, 0, 0)
    assert len(vistas) == 2 ** n
    print("Longitud", n, "orígenes y palabras diferentes", len(vistas))
    for clave in sorted(cuenta):
        print(clave, cuenta[clave])


def muestra(x, n):
    valores = orbita(x, n)
    b = x.bit_length()
    opciones, den, pesos, energia = piezas(valores, b, Counter())
    # Máximo peso repetido sobre todas las particiones con m piezas.
    maximos = [dict() for _ in range(n + 1)]
    maximos[0][0] = (0, ())
    for i in range(n):
        for m, (valor, camino) in maximos[i].items():
            for fin, h, ahorro in opciones[i]:
                candidato = valor + ahorro
                if candidato > maximos[fin].get(m + 1, (-1, ()))[0]:
                    maximos[fin][m + 1] = candidato, camino + ((fin - i, h),)
    m, (ahorro, camino) = max(maximos[n].items(), key=lambda p: (p[1][0], -p[0]))
    assert ahorro ** 2 <= 2 * m * energia
    print("Inicio", x, "n", n, "B", b, "salida", valores[-1])
    print("Máximo R/W", Fraction(ahorro, sum(pesos)), "piezas en el primer óptimo", m)
    print("Longitudes y períodos", camino)
    print("R²/(m E)", Fraction(ahorro ** 2, m * energia) if energia else "indefinido")


def extremo(n):
    b = n ** 2
    valores = orbita(2 ** n, n)
    _, pesos, cargas = tabla(valores, b)
    razon = Fraction(sum(pesos[1:]) ** 2, sum(cargas))
    inferior = Fraction((n - 1) ** 2 * b ** 2, n * (n + 1) * (b + n - 1) ** 2)
    assert inferior <= razon < 2
    print("Potencia", n, "B", b, "parte entera de 10^6 R²/E", 10 ** 6 * razon // 1)


def principal():
    analizador = argparse.ArgumentParser(description=__doc__)
    for nombre in ["longitud", "origen", "pasos", "potencias"]:
        analizador.add_argument("--" + nombre, type=int, required=True)
    args = analizador.parse_args()
    if min(vars(args).values()) < 1 or not __debug__:
        analizador.error("Se requieren enteros positivos y aserciones activas")
    censo(args.longitud)
    muestra(args.origen, args.pasos)
    for k in range(1, args.potencias + 1):
        extremo(2 ** k)


if __name__ == "__main__":
    principal()
