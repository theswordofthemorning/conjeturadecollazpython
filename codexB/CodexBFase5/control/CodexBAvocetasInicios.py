"""Avocetas. Inicios de progresiones infinitas con la misma lista completa.

Usa los resultados independientes de Frentes y Enlaces. Para cada posible
excepción al criterio de los extremos, compara las pendientes y calcula
también la traslación de los viajeros mediante sus paridades.
"""

import argparse
import csv
from collections import Counter
from pathlib import Path

import numpy as np


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def bordes(hasta):
    """Potencias consecutivas a cada lado de 2^h. R1391, R1404 y R1590."""
    tres = dos = 1
    q = t = 1
    yield 0
    for h in range(1, hasta+1):
        dos *= 2
        if 3*tres < dos:
            tres *= 3
        exige(tres < dos < 3*tres, h)
        q = max(q, (dos-1)//(dos-tres))
        t = max(t, (3*tres-1)//(3*tres-dos))
        yield h*max(q, t)//3


def paso(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def texto(pares):
    return " ".join(f"{i}/{j}" for i, j in pares)


def originales(tope):
    # Iteración literal hasta repetición del propio camino, incluso para 1.
    instantes = {}
    for n in range(1, tope+1):
        camino = {}
        y = n
        while y not in camino:
            camino[y] = len(camino)
            y = paso(y)
        exige(y == 1 or y == 2 or 1 in camino, "ciclo", n, y)
        if n > 1:
            ultimo = None
            pares = []
            for y, d in camino.items():
                if y in instantes and (ultimo is None or instantes[y] < ultimo):
                    ultimo = instantes[y]
                    pares.append((d, ultimo))
                    if ultimo == 0:
                        break
            exige(pares and pares[-1][1] == 0)
            yield n, tuple(pares)
        for y, d in camino.items():
            instantes[y] = min(d, instantes.get(y, d))


def pendientes(n, d, k):
    """Mejor pendiente por destino y hora, desempate por el origen menor."""
    caminos = []
    y = n
    peso = 1
    cota = 0
    escala = 1 << max(d, k)
    for j in range(d+1):
        caminos.append((y, escala*peso >> j))
        cota = max(cota, (y << j)//peso)
        if y%2:
            peso *= 3
        y = paso(y)
    # R1601 permite cortar en cota sin perder ningún rival ganador.
    mejora = {}
    for x in range(1, cota+1):
        z = x
        valor = escala
        for j in range(k+1):
            fila = mejora.setdefault(z, [])
            if j >= len(fila):
                fila.extend([(0, 0)]*(j+1-len(fila)))
            fila[j] = max(fila[j], (valor, -x))
            valor = (valor*(3 if z%2 else 1)) >> 1
            z = paso(z)
    pares = []
    for j, (y, p) in enumerate(caminos):
        for i, q in enumerate(mejora.get(y, ())[:k+1]):
            if q > (p, -n):
                pares.append((j, i))
                k = i-1
                break
        if k < 0:
            break
    return tuple(pares), cota


def camino(n, h):
    for _ in range(h+1):
        yield n
        n = n + (n+1)//2 if n%2 else n//2


def traslada(n, d, k, cota):
    """Otra lectura. Se construye el rival trasladado y se sigue su recorrido."""
    salto = 6**max(1, d, k)
    altos = list(camino(n+salto, d))
    destinos = {}
    for i, y in enumerate(camino(n, d)):
        destinos.setdefault(y, []).append(i)
    citas = set()
    for x in range(1, cota+1):
        impares = 0
        for j, y in enumerate(camino(x, k)):
            for i in destinos.get(y, ()):
                cambio, resto = divmod(altos[i]-y, 3**impares)
                exige(resto == 0 and cambio > 0, n, x, i, j)
                z = x + (cambio << j)
                exige(list(camino(z, j))[-1] == altos[i], "destino", n, x, i, j)
                if z < n+salto:
                    citas.add((i, j))
            impares += y%2
    return tuple(sorted((i, j) for i, j in citas if all(
        a > i or b > j or (a, b) == (i, j) for a, b in citas)))


def agrupa(ruta, fechas, cotas):
    # Para cada diagrama observado, su primer origen acota por abajo
    # todos los orígenes con el mismo H. Así se localiza el tramo corto.
    extremo = len(fechas)-1
    anterior = 1
    primero = Counter()
    suma = 0
    tope = 1
    vistos = set()
    candidatos = {}
    with ruta.open(encoding="ascii", newline="") as f:
        for fila in csv.DictReader(f):
            pares = tuple(tuple(map(int, v.split("/"))) for v in fila["pares"].split())
            a, b, c = (int(fila[r]) for r in ("primero", "ultimo", "cantidad"))
            exige(anterior < a <= b <= extremo and 1 <= c <= b-a+1, fila)
            exige(pares and pares not in vistos and pares[-1][1] == 0 and pares[-1][0] > 0)
            exige(all(d < e and k > j for (d, k), (e, j) in zip(pares, pares[1:])))
            vistos.add(pares)
            anterior = a
            i, k = pares[0]
            h = max(k, pares[-1][0])
            exige(h < len(cotas) and fechas[a] == i == fechas[b], a)
            primero[i] += c
            suma += int(fila["suma"])
            if i <= 1 and a <= cotas[h]:
                candidatos[pares] = a
                tope = max(tope, min(b, cotas[h]))
    exige(suma == extremo*(extremo+1)//2-1)
    histograma = np.bincount(fechas[2:])
    exige(primero == Counter({i: int(c) for i, c in enumerate(histograma) if c}))
    return tope, candidatos


def anclas(n, i):
    return i == 0 or (i == 1 and n%3 == 0)


def comprueba(fechas, tope, candidatos, cotas):
    casos = []
    excepciones = []
    for n, pares in originales(tope):
        i, k = pares[0]
        d = pares[-1][0]
        h = max(k, d)
        exige(i == fechas[n], n, pares)
        if not anclas(n, i) or n > cotas[h]:
            continue
        exige(candidatos[pares] <= n)
        exige(n+6**h > cotas[h], "copia demasiado baja", n, h)
        alto, cota = pendientes(n, d, k)
        copia = traslada(n, d, k, cota)
        exige(alto == copia, "traslado", n, alto, copia)
        casos.append((n, d, k, h, cotas[h], cota, texto(pares), texto(alto), texto(copia)))
        if alto != pares:
            excepciones.append(n)
    return casos, excepciones


def clasifica(fechas, extremo, excepciones):
    exige(1 < extremo < len(fechas))
    tramo = fechas[2:extremo+1]
    cero = int(np.count_nonzero(tramo == 0))
    uno_con_tres = int(np.count_nonzero(fechas[3:extremo+1:3] == 1))
    uno_sin_tres = int(np.count_nonzero(tramo == 1))-uno_con_tres
    tarde = int(np.count_nonzero(tramo > 1))
    exige(cero+uno_con_tres+uno_sin_tres+tarde == extremo-1)
    # Los múltiplos de tres nunca empiezan en 0. Si el resto es 2,
    # el impar (2n-1)/3 llega en un paso y es menor.
    exige(np.all(fechas[3:extremo+1:3] != 0) and np.all(fechas[2:extremo+1:3] == 0))
    corregir = sum(n <= extremo for n in excepciones)
    total = cero+uno_con_tres-corregir
    return (extremo, cero, uno_con_tres, uno_sin_tres, tarde, corregir, total, extremo-1-total)


def guarda(ruta, campos, filas):
    with ruta.open("w", encoding="ascii", newline="") as f:
        tabla = csv.writer(f, lineterminator="\n")
        tabla.writerow(campos.split())
        tabla.writerows(filas)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fechas", type=Path, required=True)
    p.add_argument("--frentes", type=Path, required=True)
    p.add_argument("--plazo", type=int, required=True)
    p.add_argument("--extremos", type=int, nargs="+", required=True)
    p.add_argument("--resumen", type=Path, required=True)
    p.add_argument("--casos", type=Path, required=True)
    a = p.parse_args()
    exige(len({f.resolve() for f in (a.fechas, a.frentes, a.resumen, a.casos)}) == 4)
    fechas = np.memmap(a.fechas, dtype=np.uint16, mode="r")
    exige(tuple(fechas[:3]) == (0, 65535, 0) and len(fechas) == max(a.extremos)+1)
    cotas = list(bordes(a.plazo))
    tope, candidatos = agrupa(a.frentes, fechas, cotas)
    casos, excepciones = comprueba(fechas, tope, candidatos, cotas)
    filas = [clasifica(fechas, e, excepciones) for e in a.extremos]
    guarda(a.resumen, "extremo fecha_0 fecha_1_multiplos_3 fecha_1_otros posteriores "
           "excepciones inician no_inician", filas)
    guarda(a.casos, "origen descenso socio lado borde ultimo_rival real pendientes traslado", casos)
    print(f"{len(candidatos)} listas para revisar hasta {tope}, {len(casos)} inicios en el borde")


if __name__ == "__main__":
    principal()
