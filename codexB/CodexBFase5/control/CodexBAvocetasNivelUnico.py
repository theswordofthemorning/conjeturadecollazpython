"""Cálculo exacto de las dos familias de igualdades de un solo nivel.

Los índices globales j representan i = j - t al tratar el caso z = d*t
módulo 512. Una fila con paso m y primer índice global j puede usarse
desde t = max(0,j-m+1) hasta t = j. Cada pivote conserva la fecha mínima
de sus sumandos. El modo --testigo emite y verifica una suma explícita.
"""

import argparse

BITS = 9
ANCHO = 2 ** BITS
ALTURA = 5
TOPE = 4200
OBJETIVOS = ((8, 24, 0), (4, 320, 3))


def residuos(k, peso):
    """Separar el primer paso y resolver su preimagen módulo 2^k."""
    if not 0 <= peso <= k:
        return
    if k == 0:
        yield 0
        return
    for x in residuos(k - 1, peso):
        yield 2 * x
    for x in residuos(k - 1, peso - 1):
        yield ((2 * x - 1) * pow(3, -1, 2 ** k)) % 2 ** k


def agenda():
    filas = []
    for k in range(BITS + 1):
        for v in range(ALTURA + 1):
            m = 2 ** k * 3 ** v
            if m > TOPE or k + v < ALTURA:
                continue
            claves = sorted(residuos(k, ALTURA - v))
            patron = sum(1 << (h * m) for h in range(4))
            filas.append((m, k, v, claves, patron))
    return sorted(filas)


def insertar(pivotes, fila, fin, t):
    while fila:
        p = fila.bit_length() - 1
        anterior = pivotes.get(p)
        if anterior is None or anterior[0] < t:
            pivotes[p] = (fin, fila)
            return
        fecha, otra = anterior
        if fecha < fin:
            pivotes[p] = (fin, fila)
            fin = fecha
        fila ^= otra


def vigencia(pivotes, fila, t):
    fin = ANCHO - 1
    while fila:
        pivote = pivotes.get(fila.bit_length() - 1)
        if pivote is None or pivote[0] < t:
            return t - 1
        fecha, otra = pivote
        fin = min(fin, fecha)
        fila ^= otra
    return fin


def ventanas(d, filas):
    inv = pow(d, -1, ANCHO)
    altas = [[] for _ in range(ANCHO)]
    for m, k, _, claves, patron in filas:
        for s in claves:
            primero = (s * inv) % (2 ** k)
            for j in range(primero, m + ANCHO - 1, 2 ** k):
                altas[max(0, j - m + 1)].append((j, patron << j))
    pivotes = {}
    hasta = {}
    usos = consultas = 0
    for t, nuevas in enumerate(altas):
        for fin, fila in nuevas:
            insertar(pivotes, fila, fin, t)
        for salto, tope, resto in OBJETIVOS:
            for j in range(t + (resto * inv - t) % salto, t + tope, salto):
                consultas += 1
                if hasta.get((salto, j), -1) >= t:
                    continue
                fila = (1 + (1 << salto)) << j
                fecha = vigencia(pivotes, fila, t)
                if fecha < t:
                    raise ValueError((d, (d * t) % ANCHO, j - t, salto))
                hasta[salto, j] = fecha
                usos += 1
    if consultas != 83 * ANCHO:
        raise ValueError((d, consultas))
    return consultas, usos


def verifica(d, z, i, salto, ordenes):
    impares = set()
    for k, v, a in ordenes:
        m = 2 ** k * 3 ** v
        x = d * a + z
        peso = 0
        for _ in range(k):
            peso += x % 2
            x = (3 * x + 1) // 2 if x % 2 else x // 2
        if not (0 <= k <= BITS and 0 <= v <= ALTURA and k + v >= ALTURA
                and m <= TOPE and 0 <= a < m and peso + v == ALTURA):
            raise ValueError((k, v, a))
        impares ^= {a + h * m for h in range(4)}
    if impares != {i, i + salto}:
        raise ValueError(impares)


def testigo(d, z, i, salto, filas):
    """Conservar la procedencia de las filas para una igualdad concreta."""
    inv = pow(d, -1, ANCHO)
    ordenes = []
    pivotes = {}
    for m, k, v, claves, patron in filas:
        for clave in claves:
            for a in range((clave - z) * inv % (2 ** k), m, 2 ** k):
                traza = 1 << len(ordenes)
                ordenes.append((k, v, a))
                fila = patron << a
                while fila:
                    p = fila.bit_length() - 1
                    if p not in pivotes:
                        pivotes[p] = fila, traza
                        break
                    otra, pasos = pivotes[p]
                    fila ^= otra
                    traza ^= pasos
    fila = (1 << i) + (1 << (i + salto))
    traza = 0
    while fila:
        otra, pasos = pivotes[fila.bit_length() - 1]
        fila ^= otra
        traza ^= pasos
    lista = [orden for j, orden in enumerate(ordenes) if (traza >> j) & 1]
    verifica(d, z, i, salto, lista)
    return lista


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--testigo", type=int, nargs=4, metavar=("D", "Z", "I", "SALTO"))
    opciones = parser.parse_args()
    filas = agenda()
    if opciones.testigo:
        d, z, i, salto = opciones.testigo
        if not (0 <= d < ANCHO and d % 8 in (1, 3) and 0 <= z < ANCHO and
                any(s == salto and 0 <= i < tope and (d * i + z) % s == r
                    for s, tope, r in OBJETIVOS)):
            parser.error("objetivo fuera del enunciado")
        lista = testigo(d, z, i, salto, filas)
        print("k v i")
        for orden in lista:
            print(*orden)
        print("filas", len(lista), "índices impares", i, i + salto)
        return
    print("Nivel único. Igualdades por ventanas y eliminación sobre F₂.")
    print("bits", BITS, "altura", ALTURA, "pasos", len(filas), "máximo", filas[-1][0])
    print("D_mod_8 casos objetivos reducciones")
    for clase in (1, 3):
        casos = consultas = usos = 0
        for d in range(clase, ANCHO, 8):
            n, r = ventanas(d, filas)
            consultas += n
            usos += r
            casos += ANCHO
        print(clase, casos, consultas, usos, flush=True)


if __name__ == "__main__":
    main()
