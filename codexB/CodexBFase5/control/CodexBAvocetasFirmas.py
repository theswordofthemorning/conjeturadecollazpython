"""Firmas y columnas consecutivas bajo el atajo T, por evaluación directa.

NumPy sólo se usa en los mapas completos. La búsqueda literal no alza
representantes. Calcula aparte cada T^d(i) y cada T^(d+1)(2i+1).
"""

import argparse
from collections import Counter


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def atajo(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def elemental(i, d):
    x, w = i, 0
    favorable = None
    for j in range(d):
        y = atajo(x)
        if favorable is None and not x % 2:
            favorable = j + 1 < d and y % 2 == 1
        w += x % 2
        x = y
    return (w, x), bool(favorable)


def posiciones(d):
    if d < 1:
        return {}
    fuera = {}
    k = (d - 1) // 2
    for r in range(k + 1):
        i, residuo = divmod(4 ** (k + 1) - 4 ** r, 3)
        exige(not residuo and 0 < i < 2 ** d and i not in fuera, d, k, r)
        fuera[i] = 1, (2 if d % 2 else 1)
    for k in range(3):
        for b in (0, 1):
            w = d - 2 * k - b
            if w < 2:
                continue
            for r in range(k + 1):
                salto, residuo = divmod(2 * 4 ** k + 4 ** r, 3)
                i = 2 ** (d - b) - salto
                exige(not residuo and 0 < i < 2 ** d and i not in fuera, d, k, r)
                fuera[i] = w, (3 ** w - 1) // (1 + b)
    exige(len(set(fuera.values())) == min(7, d), d)
    if d >= 7:
        exige(len(fuera) == 12 + (d + 1) // 2, d)
    return fuera


def bordes(d):
    fuera = posiciones(d)
    vistos = Counter()
    for i, firma in fuera.items():
        exige(elemental(i, d) == (firma, False), d, i, firma)
        exige(elemental(2 * i, d + 1)[0] == firma, d, i)
        for r in (-1, 1):
            exige(elemental(2 * i + r, d + 1)[0] != firma, d, i, r)
        vistos[firma] += 1
    return len(vistos), len(fuera)


def literal(d):
    # Tres búsquedas por definición, sin usar que el índice par se reduce.
    grupos, buenas, vecinas, dobles = {}, set(), set(), set()
    for i in range(1, 2 ** d):
        firma, favorable = elemental(i, d)
        grupos[i] = firma
        if favorable:
            buenas.add(firma)
    anterior = None
    for i in range(1, 2 ** (d + 1)):
        firma = elemental(i, d + 1)[0]
        if firma == anterior:
            vecinas.add(firma)
            if i % 2:
                dobles.add(firma)
        anterior = firma
    exige(buenas == dobles == vecinas, d)
    exige({i: f for i, f in grupos.items() if f not in buenas} == posiciones(d), d)
    return len(set(grupos.values())), len(buenas)


def tabla(d, bloque=131072):
    import numpy as np

    def firmas(inicio, pasos):
        # Se codifica el par (llegada, peso) en una palabra de 64 bits.
        # Con pasos <= 26 los valores intermedios y el código caben.
        x = inicio
        w = np.zeros(x.size, dtype=np.int64)
        antes = np.ones(x.size, dtype=np.bool_)
        buena = np.zeros(x.size, dtype=np.bool_)
        for j in range(pasos):
            b = x & 1
            y = (x + (2 * x + 1) * b) >> 1
            if j + 1 < pasos:
                buena |= antes & (b == 0) & ((y & 1) == 1)
            antes &= b == 1
            w += b
            x = y
        return (x << 5) + w, buena

    exige(1 <= d <= 25, d)
    n = 2 ** d - 1
    codigos = np.empty(n, dtype=np.int64)
    favorables = gemelas = contiguas = 0
    for inicio in range(1, n + 1, bloque):
        fin = min(inicio + bloque, n + 1)
        i = np.arange(inicio, fin)
        f, buena = firmas(i, d)
        impares, _ = firmas(np.arange(2 * inicio - 1, 2 * fin, 2), d + 1)
        # Los pares del piso siguiente llegan a i en un paso.
        derecha = f == impares[1:]
        ambas = derecha | (f == impares[:-1])
        exige((~buena | derecha).all(), d, inicio)
        favorables += int(buena.sum())
        gemelas += int(derecha.sum())
        contiguas += int(ambas.sum())
        # Las marcas de un mismo índice están anidadas.
        codigos[inicio - 1:fin - 1] = (f << 2) + buena + derecha + ambas

    exige(favorables == 2 ** (d - 1) - 1, d)
    fuera = posiciones(d)
    for i, (w, y) in fuera.items():
        exige(codigos[i - 1] == ((32 * y + w) << 2), d, i)
    codigos.sort()
    # La marca máxima por firma es 3 si y sólo si hay representante
    # favorable. El valor 0 excluye todo par consecutivo.
    finales = np.r_[(codigos[:-1] >> 2) != (codigos[1:] >> 2), True]
    grupos = int(finales.sum())
    marcas = (codigos[finales] & 3)
    exige(np.all((marcas == 0) | (marcas == 3)), d, "alguna marca intermedia")
    sin = codigos[finales][marcas == 0] >> 2
    esperado = Counter(32 * y + w for w, y in fuera.values())
    exige(sorted(esperado) == sin.tolist(), d, "firmas")
    for codigo, cantidad in esperado.items():
        limites = np.searchsorted(codigos, [4 * codigo, 4 * codigo + 4])
        exige(limites[1] - limites[0] == cantidad, d, codigo, cantidad)
    return n, favorables, gemelas, contiguas, grupos, len(esperado), len(fuera)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, default=17)
    p.add_argument("--literal", type=int, default=12)
    p.add_argument("--bordes", nargs="*", type=int, default=[32, 64, 127, 128, 256])
    opciones = p.parse_args()
    exige(1 <= opciones.hasta <= 25 and 0 <= opciones.literal <= opciones.hasta)
    print("d indices favorables derecha al_menos_un_lado firmas firmas_fuera indices_fuera")
    for d in range(1, opciones.hasta + 1):
        resultado = tabla(d)
        exige(resultado[-2:] == bordes(d), d)
        if d <= opciones.literal:
            exige(literal(d) == (resultado[-3], resultado[-3] - resultado[-2]), d)
        print(d, *resultado, flush=True)
    print("literal_hasta", opciones.literal)
    for d in opciones.bordes:
        exige(1 <= d, d)
        print("solo_bordes", d, *bordes(d), flush=True)


if __name__ == "__main__":
    main()
