"""Contraste doble de cilindros, primeros cruces y ganador a reloj finito."""
from argparse import ArgumentParser
from collections import Counter


def paso(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def opciones():
    # A=1 y R=2 incluyen la vacía y un aterrizaje exacto.
    return (("sube", 1, 1), ("sube", 3, 2), ("sube", 2, 1),
            ("sube", 9, 4), ("baja", 1, 2), ("baja", 3, 8),
            ("baja", 1, 3), ("banda", 1, 2))


def por_fuentes(h):
    # A partir de las clases binarias hacia delante obtener todos los e.
    m = 3**h
    filas = [[0] * m for _ in opciones()]
    mejor = [(0, 0, 0)] * m
    vistos = set()
    columnas = []
    for d in range(h + 1):
        for b in range(1 << d):
            sitio = b
            bits = []
            for _ in range(d):
                bits.append(sitio % 2)
                sitio = paso(sitio)
            r = sum(bits)
            p = 3**r
            e = (sitio << d) - b * p
            clave = (d, r, e)
            assert clave not in vistos
            vistos.add(clave)
            primero = sitio % p
            columnas.append((d, r, b, sitio))
            precio = p << (h - d)
            suma = e << (h - d)
            for z in range(primero, m, p):
                mejor[z] = max(mejor[z], (precio, suma, d))
            precios = [1 << h]
            for bit in reversed(bits):
                precios.append(precios[-1] * (3 if bit else 1) // 2)
            assert precios[-1] == precio
            for f, (clase, num, den) in zip(filas, opciones()):
                objetivo = num << h
                if clase == "sube":
                    vale = (precio * den >= objetivo and
                            all(g * den < objetivo for g in precios[:-1]))
                elif clase == "baja":
                    vale = (r > 0 and precio * den <= objetivo and
                            all(g * den > objetivo for g in precios[:-1]))
                else:
                    vale = precio * den >= objetivo and 4 * max(precios) <= 9 << h
                if vale:
                    for z in range(primero, m, p):
                        f[z] += precio if clase == "baja" else 1
    return filas, mejor, columnas


def por_inversas(y, h):
    # Invertir enteros concretos sin consultar la tabla de clases.
    totales = [0] * len(opciones())
    unidades = [set() for _ in opciones()]
    pendientes = [(y, 0, 1 << h, 0, 1 << (h + 1), None)]
    ganador = y
    largo = 0
    ganancia = 1 << h
    while pendientes:
        x, i, g, techo, piso, unidad = pendientes.pop()
        if x < ganador:
            ganador, largo, ganancia = x, i, g
        for j, (accion, num, den) in enumerate(opciones()):
            objetivo = num << h
            if accion == "sube":
                totales[j] += int(techo * den < objetivo <= g * den)
            elif accion == "baja":
                if unidad is not None and g * den <= objetivo < piso * den:
                    assert unidad % 3 != 0 and unidad not in unidades[j]
                    assert unidad * num <= 2 * den * y
                    unidades[j].add(unidad)
                    totales[j] += g
            elif g * den >= objetivo and 4 * max(techo, g) <= 9 << h:
                totales[j] += 1
        if i == h:
            continue
        a = max(techo, g)
        b = min(piso, g)
        pendientes.append((2 * x, i + 1, g // 2, a, b, unidad))
        if x % 3 == 2:
            pendientes.append(((2*x-1)//3, i+1, (3*g)//2, a, b, x))
    return totales, ganador, largo, ganancia


def contrastar(h, bits):
    m = 3**h
    filas, mejores, columnas = por_fuentes(h)
    paso_binario = 1 << bits
    por_destino = Counter()
    por_origen = Counter()
    maximo = 0
    for z in range(m):
        y = z + m**4
        valores, x, d, g = por_inversas(y, h)
        maximo = max(maximo, y)
        assert valores == [f[z] for f in filas]
        assert (g, (y << h) - x * g, d) == mejores[z]
        if d >= bits:
            salto = (m << h) // g
            for i in range(9):
                por_destino[d, (x + i * salto) % (9 * paso_binario)] += g*g
    # Ley de los bits inclinados y trits de la fuente independientes.
    # La extensión de m a 9m a la salida conserva los dos trits de entrada.
    for d, r, b, sitio in columnas:
        if d < bits:
            continue
        p = 3**r
        for u in range(9 * m // p):
            z = (sitio + p*u) % m
            precio, suma, _ = mejores[z]
            if precio != p << (h - d):
                continue
            if (sitio << h) - b * precio != suma:
                continue
            por_origen[d, (b + (u << d)) % (9 * paso_binario)] += p * p * 4**(h-d)
    assert por_destino == por_origen and por_origen
    print("Pasos", h, "palabras", len(columnas), "destinos", m, "ultimo", maximo)
    print("Clase umbral raíces_activas suma máximo")
    for filtro, f in zip(opciones(), filas):
        nombre, num, den = filtro
        print(nombre, "%d/%d" % (num, den), sum(x > 0 for x in f), sum(f), max(f))
    print("En baja las sumas y máximos llevan factor", 1 << h)
    print("Identidad del ganador por fecha y clase mod", 9 * paso_binario,
          "pares positivos", len(por_origen))
    for d in range(bits, h + 1):
        print(d, sum(v for (j, _), v in por_destino.items() if j == d), 9*m*4**h)


if __name__ == "__main__":
    a = ArgumentParser()
    a.add_argument("--pasos", type=int, required=True)
    a.add_argument("--bits", type=int, required=True)
    args = a.parse_args()
    if not 1 <= args.bits <= args.pasos <= 12:
        a.error("Requiere 1 ≤ bits ≤ pasos ≤ 12")
    contrastar(args.pasos, args.bits)
