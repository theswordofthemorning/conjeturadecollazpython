"""Cuenta uniforme de palabras y contraste directo de las tres familias de sitios."""

import argparse
from hashlib import sha256
from math import comb


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def traza(x, plazo):
    yield x
    for _ in range(plazo):
        x = paso(x)
        yield x


def vivos(n, j):
    # Reflejar el tramo anterior a la primera llegada a cero.
    return sum(comb(n, i) for i in range(n + 1) if -j < 2 * i - n <= j)


def comprobar_formula(tope):
    anterior = [0] + [1] * (tope + 1)
    for n in range(tope + 1):
        assert anterior[1] == comb(n, n // 2)
        for j, valor in enumerate(anterior):
            assert valor == vivos(n, j)
        anterior = [0] + [anterior[j - 1] + anterior[j + 1]
                          for j in range(1, len(anterior) - 1)]
    print(f"Recurrencia y reflexión coinciden hasta n={tope}, j≤{tope + 1}−n.")


def extremos(t, d):
    m, resto = divmod(3 ** d * (9 * t + 8), 2 ** (d + 7))
    assert resto == 0
    k, l = 64 * m - 1, 384 * m - 2
    return 9 * k + 7, 9 * l + 7, 81 * k + 64, 81 * l + 64


def alinear(t, s, d, x, y):
    a = s - d - 1
    u, v, p, q = extremos(t, d)
    sitios = []
    for origen, pasos in ((u, a), (v, a + 1), (p, a), (q, a + 1)):
        sitios.append(list(traza(origen, pasos))[-1])
    assert sitios[:2] == [x, y] and sitios[2] == sitios[3]
    pares = sum(g % 2 == 0 for g in list(traza(-17, a))[:-1])
    return sitios[2], pares


def pesos(x, n):
    w = 0
    yield w
    for _ in range(n):
        w += x % 2
        x = paso(x)
        yield w


def uniforme(s, n, corte, prefijo):
    """Enumerar todos los residuos de t posteriores al prefijo."""
    assert prefijo in (1, 30)
    j0 = 1 if prefijo == 1 else 29
    b = 4 * ((s - corte - 8) // 11) - 4 - prefijo
    assert b > 0
    modulo = 2 ** (s + prefijo)
    base = (-2 ** s * pow(3 ** s, -1, modulo) - 8) * pow(9, -1, modulo) % modulo
    # Calcular una vez los tres sitios por fase y comprobar el incremento.
    def centros(t):
        x = list(traza(9 * t + 7, s))[-1]
        y = list(traza(81 * t + 64, s))[-1]
        assert x == 3 * y + 2 and (x + 2) % 2 ** prefijo == 0
        sitios = [(x, 0), (y, 1)]
        for d in range(corte, corte + 8):
            z, e = alinear(t, s, d, x, y)
            sitios.append((z, e - 3))
        return sitios

    inicial = centros(base)
    otro = centros(base + modulo)
    assert all(j == k and v - u == 2 ** prefijo * 3 ** (s + 2 - j)
               for (u, j), (v, k) in zip(inicial, otro))
    vistas = set()
    cuenta = [0] * 9
    juntas = 0
    for i in range(2 ** n):
        origenes = [u + i * (v - u) for (u, _), (v, _) in zip(inicial, otro)]
        listas = [list(pesos(u, prefijo + n)) for u in origenes]
        x, y = listas[:2]
        assert x[prefijo] - y[prefijo] + 1 == j0
        vistas.add(tuple(x[prefijo:]))
        buenas = [all(1 + u > v for u, v in zip(x, y))]
        for (_, j), z in zip(inicial[2:], listas[2:]):
            buenas.append(all(j - 1 + v > w for v, w in zip(y, z)))
        for k, buena in enumerate(buenas):
            cuenta[k] += buena
        juntas += all(buenas)
    assert len(vistas) == 2 ** n and cuenta[0] >= vivos(n, j0)
    assert min(cuenta[1:]) >= vivos(n, b)
    cota = max(0, vivos(n, j0) - 8 * (2 ** n - vivos(n, b)))
    assert juntas >= cota
    print(f"prefijo={prefijo}, s={s}, D={corte}, n={n}, b={b}, palabras={len(vistas)}, "
          f"positivas juntas={juntas}, cota={cota}, por comparación={cuenta}")


def trayectoria_completa(h, k, corte):
    assert h % 5 == 0 and k >= 0
    s = (2 * h + 124) // 125
    assert s - corte - 8 >= 6
    plazo = 122 * (h + 5) // 125 + 1
    r = 3 * (h + 5) // 200 + 1
    modulo = 2 ** (s + 30)
    factor = 3 ** (r + 4)
    resto = (-2 ** s * pow(3 ** s, -1, modulo) - 8) * pow(9 * factor, -1, modulo)
    base = resto % modulo * factor
    periodo = modulo * factor
    inferior = 16 * 2 ** h
    t = base + ((inferior - 19 - 24 * base + 24 * periodo - 1) // (24 * periodo) + k) * periodo
    assert inferior <= 24 * t + 19 < 2 * inferior and t % factor == 0
    v, residuo = divmod(9 * t + 8, 2 ** s)
    assert residuo == 0 and v % 2 and (3 ** s * v + 1) % 2 ** 30 == 0
    grupo_x = set(traza(9 * t + 7, plazo))
    grupo_y = set(traza(81 * t + 64, plazo))
    grupo_z = set()
    for d in range(corte, corte + 8):
        u, w, p, q = extremos(t, d)
        grupo_x.update(traza(u, plazo))
        grupo_y.update(traza(w, plazo))
        grupo_z.update(traza(p, plazo))
        grupo_z.update(traza(q, plazo))
    assert grupo_x.isdisjoint(grupo_y)
    assert grupo_x.isdisjoint(grupo_z) and grupo_y.isdisjoint(grupo_z)
    huella = sha256(hex(t).encode('ascii')).hexdigest()
    print(f"h={h}, k={k}, s={s}, r={r}, D={corte}, H={plazo}, "
          f"sitios disjuntos={len(grupo_x)},{len(grupo_y)},{len(grupo_z)}")
    print("SHA-256 de hex(t)", huella)
    # La separación de estos conjuntos no comprueba la hipótesis extra de A236.
    k0 = (9 * t + 8) // 2 - 1
    for fecha, x in enumerate(traza(9 * k0 + 7, plazo - 1)):
        if 64 * x < 9 * k0 + 7 and x % 3:
            e = next(a for a in range(1, 7) if 2 ** a * x % 9 == 7)
            i = (2 ** e * x - 7) // 9
            assert i < k0 and i % 2 == 1 and 9 * i + 7 == 2 ** e * x
            camino = list(traza(9 * i + 7, e))
            assert camino[-1] == x and all(y % 2 == 0 for y in camino[:-1])
            print(f"Control de visitante en K₀, fecha={fecha}, mitades={e}, impares=0")
            break
    else:
        print("El criterio de 64 no produjo un visitante en el plazo.")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--tope", type=int, required=True)
    opciones.add_argument("--bits", type=int, required=True)
    opciones.add_argument("--serie", type=int, nargs=2, action="append", required=True)
    opciones.add_argument("--corte", type=int, required=True)
    opciones.add_argument("--caso", type=int, nargs=2, action="append", required=True)
    argumentos = opciones.parse_args()
    assert argumentos.tope >= 0 and argumentos.bits >= 0 and argumentos.corte >= 0
    comprobar_formula(argumentos.tope)
    for longitud, racha in argumentos.serie:
        uniforme(racha, argumentos.bits, argumentos.corte, longitud)
    for altura, indice in argumentos.caso:
        trayectoria_completa(altura, indice, argumentos.corte)
