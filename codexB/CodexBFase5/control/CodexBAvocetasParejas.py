"""Plazos de R966 y R986 y verificación del árbol de cada prefijo.

Se reutilizan los plazos de pareja de R922 tras verificar cada camino.
La partición del tablero se reconstruye también desde la valuación de
cada índice, y se comprueba la conectividad por unión de componentes.
"""

import argparse
from collections import Counter
from pathlib import Path
import runpy


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def plazos(herramientas, caminos, d, contrasta):
    tabla = [0]
    for r in range(1, 4 * d + 1):
        x = 4 * r - 1
        y = x + 4 * d
        caminos.registra(x)
        caminos.registra(y)
        q = caminos.pareja(x, y)
        if contrasta:
            exige(herramientas["literal"](x, y, q) == q, d, r, q)
        tabla.append(q)
    return tabla


def direccion(r):
    s = 0
    while r % 3 == 0:
        r //= 3
        s += 1
    return s, r * 2 ** s


def raiz(padres, i):
    while padres[i] != i:
        padres[i] = padres[padres[i]]
        i = padres[i]
    return i


def arbol(p, a, t, d, entradas, tabla):
    """Se numeran los vértices a+p*i. Cada arista debe unir dos componentes."""
    n = 3 ** (t + 1)
    padres = list(range(n))
    q = ambas = 0
    for j in range(t + 1):
        s = t - j
        b = 3 ** j
        r = pow(2, -s, p) * a % p
        for i in range(2 * b):
            x = r + p * i
            columna = x * 3 ** s
            y = x * 2 ** s
            z = (x + b * p) * 2 ** s
            exige(entradas.pop(columna) == (s, y), a, columna)
            exige(direccion(columna + d) == (s, z), a, columna + d)
            exige(0 < y < z < 3 * d and y % p == a == z % p, p, y, z)
            u = raiz(padres, y // p)
            v = raiz(padres, z // p)
            exige(u != v, "ciclo", p, a, j, i)
            padres[u] = v
            q = max(q, tabla[columna])
            ambas = max(ambas, q, tabla[columna + 2 * d])
    exige(len({raiz(padres, i) for i in range(n)}) == 1, "desconectado", p, a)
    return q, ambas


def contraste(w, l, tabla):
    d = 3 ** w
    p = 3 ** l
    t = w - l
    grupos = 2 * p // 3
    entradas = {}
    for r in range(1, 2 * d + 1):
        s, y = direccion(r)
        if s <= t:
            entradas[r] = s, y
    n = 3 ** (t + 1) - 1
    exige(len(entradas) == n * grupos, n, grupos)
    plazos = [(arbol(p, a, t, d, entradas, tabla), a)
              for a in range(1, p) if a % 3]
    exige(not entradas, "faltan columnas", len(entradas))
    uno = [(q, a) for (q, _), a in plazos]
    dos = [(q, a) for (_, q), a in plazos]
    return (w, l, grupos, n, uno[0][0], *min(uno), max(uno)[0],
            dos[0][0], *min(dos), max(dos)[0])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, default=10)
    p.add_argument("--prefijo", type=int, default=6)
    p.add_argument("--literal", type=int, default=6)
    p.add_argument("--maximo", type=int, default=640)
    op = p.parse_args()
    if op.hasta < 1 or op.prefijo < 1 or op.literal < 0 or op.maximo < 1:
        p.error("se requieren alturas y máximo positivos, contraste literal no negativo")
    herramientas = runpy.run_path(str(Path(__file__).with_name("CodexBAvocetasTolerancia.py")))
    caminos = herramientas["Caminos"](op.maximo)
    resumen = herramientas["resumen"]
    print("T par x/2 e impar (3x+1)/2, tiempo inicial cero, relojes independientes.")
    print("R966. Plazos de 4r-1 y 4(r+D)-1, r de 1 a 2D. K=1. Literal hasta", op.literal)
    print("w D columnas q_todas q_admite F_antes F_admite, y lo mismo para dos parejas.")
    filas = []
    for w in range(op.hasta + 1):
        d = 3 ** w
        tabla = plazos(herramientas, caminos, d, w <= op.literal)
        uno = Counter(tabla[1:2 * d + 1])
        dos = Counter(max(tabla[i], tabla[i + 2 * d]) for i in range(1, 2 * d + 1))
        print(w, d, *resumen(d, uno), *resumen(d, dos), flush=True)
        for l in range(1, min(w, op.prefijo) + 1):
            filas.append(contraste(w, l, tabla))
    print("R986. Sin tolerancia. Por tipo de prueba se muestra el plazo para a=1,")
    print("el mejor plazo, el menor resto que lo logra y el peor plazo entre todos los restos.")
    print("w l restos columnas_por_resto [primera pareja] [dos parejas]")
    for fila in filas:
        print(*fila)
    print("árboles", sum(f[2] for f in filas), "aristas", sum(f[2] * f[3] for f in filas))
    print("enteros registrados", len(caminos.falta), "mayor tiempo hasta 2", max(caminos.falta.values()))


if __name__ == "__main__":
    main()
