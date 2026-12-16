"""Clases binarias con salida uniforme en 30805 módulo 32768."""
from collections import Counter
from math import comb


def exigir(condicion, datos):
    if not condicion:
        raise ValueError(datos)


def marca(i, p, z):
    w = 3**p
    reloj = 2**i
    return (2*w < reloj or (z % 9 == 2 and w < reloj)
            or (z % 81 == 20 and w < 9*reloj))


def hijo(z, impar):
    return (41*(3*z+1 if impar else z)) % 81


def avanzar(vivas, i):
    nuevas = Counter()
    marcas = Counter()
    for (p, z), cantidad in vivas.items():
        lados = []
        for u in (0, 1):
            y = hijo(z, u)
            toca = marca(i+1, p+u, y)
            if not toca:
                nuevas[p+u, y] += cantidad
            lados.append(toca)
        marcas[tuple(lados)] += cantidad
    return nuevas, marcas


def umbral(n):
    p, w = 0, 1
    while w < n:
        p += 1
        w *= 3
    return p


def inversa(vivas, fecha):
    # Para cada destino contar sus antecedentes pares y, si procede, los
    # tres residuos impares. La barrera se calcula antes de sumar las masas.
    minimo = umbral(2**(fecha-1))
    izquierdo = umbral(2**fecha)
    derecho = izquierdo+2
    nuevas = {}
    for y in range(81):
        if y % 3 == 0:
            continue
        piso = derecho if y == 20 else izquierdo if y % 9 == 2 else minimo
        b = ((2*y-1)//3) % 27
        for p in range(max(piso, 10), fecha-4):
            n = vivas.get((p, (2*y) % 81), 0)
            if y % 3 == 2:
                n += (vivas.get((p-1, b), 0)+vivas.get((p-1, b+27), 0)
                      +vivas.get((p-1, b+54), 0))
            if n:
                nuevas[p, y] = n
    return nuevas


def cotas(d):
    j = d-15
    n = j-4
    inferior = (comb(n, umbral(2**n))+n-1)//n
    superior = sum(comb(j, w) for w in range(j+1) if 4*3**(10+w) > 2**d)
    return inferior, superior


def filas():
    vivas = {(10, 2): 1}
    for d in range(15, 400):
        nuevas, grupos = avanzar(vivas, d)
        exigir(inversa(vivas, d+1) == nuevas, ('recurrencia', d))
        ambas = grupos[True, True]
        par = grupos[True, False]
        impar = grupos[False, True]
        ninguna = grupos[False, False]
        exigir(ambas+par+impar+ninguna == sum(vivas.values()), ('origen', d))
        exigir(par+impar+2*ninguna == sum(nuevas.values()), ('hijos', d))
        if d >= 20:
            total = 2**(d-15)
            anteriores = total-sum(vivas.values())
            pendientes = par+impar+ninguna
            bajo, alto = cotas(d)
            exigir(bajo <= pendientes <= alto, ('cotas', d))
            yield d, total, anteriores, ambas, par, impar, ninguna, pendientes, bajo, alto
        vivas = nuevas
