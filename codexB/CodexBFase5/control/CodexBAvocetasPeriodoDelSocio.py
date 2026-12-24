"""Avocetas, R1405–1415. Certificados para los dos bordes y el período.

El recorrido de los primeros pisos es directo y conserva incluso a los
orígenes eliminados. El resto usa las cotas inferiores del mínimo.
"""

import argparse
import csv
from pathlib import Path


def exige(b, *datos):
    if not b:
        raise ValueError(datos)


def intervalos():
    """Fracciones r/a y s/b. Los dos factores valen desde max(a,b) hasta a+b-1."""
    a, r, b, s = 1, 0, 1, 1
    dos_a, tres_r, dos_b, tres_s = 2, 1, 2, 3
    inicio = 1
    while True:
        exige(a * s == b * r + 1 and inicio == max(a, b), "determinante")
        exige(tres_r < dos_a and dos_b < tres_s, "signos")
        q = (dos_a - 1) // (dos_a - tres_r)
        t = (tres_s - 1) // (tres_s - dos_b)
        yield inicio, a + b - 1, q, t, a, r, b, s
        inicio = a + b
        potencia_dos, potencia_tres = dos_a * dos_b, tres_r * tres_s
        if potencia_tres < potencia_dos:
            a, r, dos_a, tres_r = inicio, r + s, potencia_dos, potencia_tres
        else:
            b, s, dos_b, tres_s = inicio, r + s, potencia_dos, potencia_tres


def borde(d, q, t):
    return max(q * d // 3, t * max(d - 3, 0) // 3)


def directos(hasta):
    """Control independiente por potencias consecutivas para alturas moderadas."""
    tres = 1
    q = t = 1
    dos = 1
    for d in range(1, hasta + 1):
        dos *= 2
        if 3 * tres < dos:
            tres *= 3
        exige(tres < dos < 3 * tres, "potencia", d)
        q = max(q, (dos - 1) // (dos - tres))
        t = max(t, (3 * tres - 1) // (3 * tres - dos))
        yield d, q, t


def compara(hasta):
    datos = intervalos()
    actual = next(datos)
    for d, q, t in directos(hasta):
        if d > actual[1]:
            actual = next(datos)
        exige(actual[2:4] == (q, t), "comparación", d)


def primeros(hasta):
    """Compara sin poda los criterios Vence y Elegida en la franja necesaria."""
    limites = [0] + [borde(*t) for t in directos(hasta)]
    B = max(limites) + hasta // 3
    valor = list(range(B + 1))
    peso = [0] * (B + 1)
    puntuacion = {}
    menores = {}
    total = 0
    excepciones = []
    for d in range(hasta + 1):
        for x, y in enumerate(valor):
            oferta = (3**peso[x] << (hasta - d), -x, d)
            if y not in puntuacion or oferta > puntuacion[y]:
                puntuacion[y] = oferta
            if y not in menores or x < menores[y]:
                menores[y] = x
        for n in range(1, limites[d] + 1):
            total += 1
            y = valor[n]
            vence = menores[y] == n
            elegida = puntuacion[y][1:] == (-n, d)
            if vence != elegida:
                excepciones.append((d, n, vence, elegida))
        for x, y in enumerate(valor):
            peso[x] += y % 2
            valor[x] = (3 * y + 1 if y % 2 else y) // 2
    exige(excepciones == [(d, 1, True, False) for d in range(2, hasta + 1)],
          "excepciones", excepciones)
    print("Cotejo directo hasta", hasta, "máximo margen", max(limites),
          "comparaciones", total, "diferencias en 1", len(excepciones))


def limites(archivo, M, ampliaciones):
    with archivo.open(encoding="utf-8") as f:
        filas = list(csv.DictReader(f))
    cotas = [0]
    for i, fila in enumerate(filas, 1):
        v = int(fila["minimo"] or M + 1)
        exige(i == int(fila["d"]) and cotas[-1] <= v <= M + 1, "fecha", i)
        cotas.append(v)
    exige(cotas[-1] == M + 1 and not filas[-1]["minimo"], "último piso")
    for archivo in ampliaciones:
        with archivo.open(encoding="utf-8") as f:
            ultima = list(csv.DictReader(f))[-1]
        d = int(ultima["altura"])
        exige(int(ultima["firmes"]) == 0, "aún quedan firmes", d)
        nuevo = 2**int(ultima["bits"])
        exige(nuevo > M and d >= len(cotas) - 1, "orden de las ampliaciones", d)
        cotas.extend([M + 1] * (d + 1 - len(cotas)))
        cotas[d] = nuevo + 1
        M = nuevo
    return cotas


def alcance(M, ambos):
    """Último d con B_d<=M o con margen_d<=M, según el indicador."""
    for ini, fin, q, t, a, r, b, s in intervalos():
        maximo = (3 * M + 2) // q
        if ambos:
            maximo = min(maximo, 3 + (3 * M + 2) // t)
        if maximo >= fin:
            continue
        d = max(ini - 1, maximo)
        exige(max(a, b) <= d + 1 < a + b and a * s == b * r + 1, "pares")
        exige(3**r < 2**a and 2**b < 3**s, "signos")
        fallo = borde(d + 1, q, t) if ambos else q * (d + 1) // 3
        exige(fallo > M, "corte")
        return d, fallo, (a, r, b, s), (q, t)


def ejecutar(a):
    compara(a.cotejar)
    primeros(a.base)
    cotas = limites(a.tabla, a.limite, a.ampliar)
    exige(0 < a.base < len(cotas) - 1, "base")
    for d, q, t in directos(len(cotas)):
        if d > a.base:
            exige(borde(d, q, t) < cotas[d - 1], "no basta el mínimo", d)
    M = cotas[-1] - 1
    print("Mínimo superior a", M, "desde", len(cotas) - 1)
    for ambos in (True, False):
        d, siguiente, par, factores = alcance(M, ambos)
        exige(d >= len(cotas), "límite sin margen")
        if ambos:
            print("Coincidencia para n>1 y todos los plazos hasta", d)
        else:
            print("Sin preguntas en los pisos", a.base, "a", d - 1)
        print("Primer borde fuera del mapa", d + 1, siguiente, "par", *par,
              "factores", *factores)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tabla", required=True, type=Path)
    p.add_argument("--limite", required=True, type=int)
    p.add_argument("--base", type=int, default=81)
    p.add_argument("--cotejar", type=int, default=25000)
    p.add_argument("--ampliar", action="append", type=Path, default=[])
    ejecutar(p.parse_args())
