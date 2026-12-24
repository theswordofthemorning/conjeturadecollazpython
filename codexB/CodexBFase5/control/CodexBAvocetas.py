"""Avocetas R629–674. Contrastes finitos con T, incluyendo el ciclo de 1.
Genera los 45 plazos, compara las firmas y recorre directamente cada ventana.
"""
import argparse
from ast import literal_eval
from itertools import combinations, permutations
from pathlib import Path
import re

CRUCES = Path(__file__).resolve().parents[1] / "cruces"


def exigir(condicion, datos):
    if not condicion:
        raise ValueError(datos)


def tabla_lean(modulo, nombre):
    fuente = (CRUCES / f"CodexBAvocetas{modulo}.lean").read_text(encoding="utf8")
    lista = re.search(rf"(?ms)^def {nombre} : List .*? :=\s*(\[.*?\])\s*\n\n", fuente)
    exigir(lista, (modulo, nombre))
    return literal_eval(lista.group(1))


def determinante(escalas):
    """Expansión por permutaciones y por diferencias en característica dos."""
    filas = set()
    for orden in permutations(escalas):
        filas ^= {sum(j * a for j, a in enumerate(orden))}
    # El determinante lleva una traslación por cada pareja. R633 usa
    # sólo una por etapa. Se comprueba aparte esa consecuencia más fuerte.
    producto = {sum(a for a, _ in combinations(escalas, 2))}
    for a, b in combinations(escalas, 2):
        producto ^= {i + b - a for i in producto}
    exigir(filas == producto, escalas)
    triangulo(escalas, {i - min(producto) for i in producto})


def triangulo(escalas, polinomio):
    """Reducción binaria de las ecuaciones originales en una ventana finita."""
    base = {}

    def resto(fila):
        while fila and fila.bit_length() in base:
            fila ^= base[fila.bit_length()]
        return fila

    n = len(escalas) - 1
    ancho = max(polinomio) + 5
    espacio = ancho + n * max(escalas)
    for r in escalas:
        for i in range(ancho):
            fila = resto(sum(1 << (j * espacio + i + j * r) for j in range(n + 1)))
            if fila:
                base[fila.bit_length()] = fila
    origen = n * espacio + sum(escalas[:-1])
    for i in range(ancho - max(polinomio)):
        ley = sum(1 << (origen + i + salto) for salto in polinomio)
        exigir(resto(ley) == 0, (escalas, i))


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def visita(x, limite):
    """Primera fecha de cada valor observado. Se corta sólo al repetirse."""
    fechas = {}
    for reloj in range(limite + 1):
        if x in fechas:
            break
        fechas[x] = reloj
        x = paso(x)
    return fechas


def cita(a, b):
    return min((max(a[k], b[k]) for k in a.keys() & b.keys()), default=None)


def estado(x, d):
    impares = 0
    for _ in range(d):
        impares += x % 2
        x = paso(x)
    return x, impares


def v(d, i, p):
    return 8 + 18 * ((p << d) + i)


def plazos(d, i, limite):
    fechas = [visita(v(d, i, p), limite) for p in range(4)]
    pares = [cita(a, b) for a, b in combinations(fechas, 2)]
    exigir(None not in pares, ("aumentar --limite", d, i))
    # combinations enumera 01, 02, 03, 12, 13, 23.
    return [max(pares[k], pares[5 - k]) for k in range(3)]


def quince(copias, limite):
    datos = [plazos(4, i, limite) for i in range(1, 16)]
    exigir(datos == tabla_lean("Quince", "datos"), datos)
    print("Fila V a profundidad 4. Coste máximo de los dos relojes por pareja")
    print("i 01|23 02|13 03|12")
    for i, fila in enumerate(datos, 1):
        print(i, *fila)
        j = i
        for r in range(1, copias + 1):
            j = 64 * j + 28
            nueva = plazos(4 + 6 * r, j, limite)
            exigir(nueva == [t + 6 * r for t in fila], (r, i, j, nueva))
    fijo = [max(c) for c in zip(*datos)]
    libre = max(map(min, datos))
    forzadas = [next(i for i, f in enumerate(datos, 1)
                     if [j for j, h in enumerate(f) if h <= libre] == [k])
                for k in range(3)]
    exigir((fijo, libre, forzadas) == ([82, 74, 77], 70, [9, 11, 5]), datos)
    print("Fijos, libre y testigos a ese plazo", *fijo, libre, *forzadas)
    print("Copias de las 15 columnas después del nivel 4", copias)


def extremos(limite):
    """La primera copia puede mejorar el margen individual, aunque no el del par doble."""
    originales = [cita(visita(62 << r, limite), visita(926 << r, limite))
                  for r in range(7)]
    exigir(estado(926, 11)[0] == 16 * 62, originales)
    exigir(originales == [max(15, r + 11) for r in range(7)], originales)
    print("Primeros plazos de 62 y 926 multiplicados por 2^r, r de 0 a 6", *originales)
    for d, i, u, t, encuentro in [(5, 28, 8, 10, 20), (14, 1379, 0, 18, 614654)]:
        a, b = v(d, i, 2), v(d, i, 3)
        z, _ = estado(v(d, i, 0), d + 1)
        h = cita(visita(a, d + 5), visita(b, d + 5))
        exigir(estado(a, u)[0] == encuentro == estado(b, t)[0] and z != 1, (d, i))
        print("Relojes libres. d i z x y u t valor primer_plazo", d, i, z, a, b, u, t,
              encuentro, h)


def mascara(d, e, p):
    """Sufijo 1, prefijos de 0 a p. Se siguen los dos relojes desde el inicio."""
    citas = set()
    vistos = {}
    for j in range(p + 1):
        x = 1 + (j << d)
        for i in range(d + e + 1):
            otros = vistos.setdefault(x, [])
            if otros and otros[-1] == j:
                break
            citas.update((q, j) for q in otros)
            otros.append(j)
            x = paso(x)
    return citas


def firmas(d, e, k, p):
    """R657. Una coordenada es el valor, la otra el coeficiente del parámetro."""
    z, w = estado(1, d - k)
    residuo = pow(3, w, 1 << e)
    vistos, citas = {}, set()
    for j in range(p + 1):
        x = z + (residuo * j << k)
        pendiente = j << (k + e)
        for i in range(k + e + 1):
            otros = vistos.setdefault((x, pendiente), set())
            citas.update((q, j) for q in otros if q != j)
            otros.add(j)
            if i != k + e:
                pendiente = pendiente * (3 if x % 2 else 1) // 2
                x = paso(x)
    return citas


def circulo(margenes, p):
    print("Sufijo 1. e, corte, período garantizado y mínimo observado en vueltas")
    for e in range(margenes + 1):
        m = 2
        k = (12 * m * m + 1) * (e + ((m + p) * m).bit_length())
        corte = k + 2 * (2 * (k + e) + (m + p).bit_length() + e) + m.bit_length()
        n = 1 if e <= 1 else 1 << max(1, e - 2)
        tabla = []
        for d in range(corte, corte + 2 * n):
            actual = mascara(d, e, p)
            exigir(actual == mascara(d + 2 * n, e, p) == firmas(d, e, k, p), (d, e))
            tabla.append(actual)
        minimo = next(r for r in range(1, n + 1) if tabla == tabla[2*r:] + tabla[:2*r])
        print(e, corte, n, minimo)


def detectores(maximo):
    n = 0
    for z in range(1, maximo + 1):
        for v in range(1, maximo + 1):
            a, b = z + 2*v, z + 3*v
            exacta = estado(a, 4)[0] == estado(b, 3)[0]
            exigir(exacta == (z == 1 and v % 8 == 1), (z, v))
            if z < v and v >= 9 and v % 8 in (1, 3):
                local = cita(visita(a, 4), visita(b, 4)) is not None
                exigir(local == (z in (1, v - 1) and v % 8 == 1), (z, v))
                n += 1
    print("Pares (z,v) contrastados para el detector y para los dos extremos", maximo**2, n)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--copias", type=int, default=5)
    p.add_argument("--limite", type=int, default=1000)
    p.add_argument("--margen", type=int, default=7)
    p.add_argument("--prefijo", type=int, default=9)
    p.add_argument("--maximo", type=int, default=256)
    a = p.parse_args()
    if min(vars(a).values()) < 0:
        p.error("Se requieren parámetros no negativos")
    casos = 0
    for n in range(1, 8):
        for escalas in [range(n), [j*j + 2 for j in range(n)], [2**j for j in range(n)]]:
            determinante(escalas)
            casos += 1
    print("Determinantes por dos expansiones independientes", casos)
    quince(a.copias, a.limite)
    extremos(a.limite)
    circulo(a.margen, a.prefijo)
    detectores(a.maximo)


if __name__ == "__main__":
    principal()
