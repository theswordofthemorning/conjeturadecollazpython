"""Avocetas. Tres bordes de los dos relojes y sus primeros cortes.

Entrada local: tabla de prefijos firmes por altura. Entrada externa
opcional: hipótesis de demora marcada como tal. La verificación de las
razones enormes usa dos cotas racionales, sin logaritmos de máquina.
"""

import argparse
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ESCALA = 10**50
AJUSTES = ("tercios", "bloques", "ventanas")


def exige(h, *datos):
    if not h:
        raise ArithmeticError(datos)


def caja(x, a, y, b):
    # Intervalo dirigido para la razón x^a/y^b, en unidades de ESCALA.
    exige(0 <= a < 2**64 and 0 <= b < 2**64 and min(x, y) > 0)
    l = u = ESCALA
    for i in range(63, -1, -1):
        f = x**((a >> i) & 1)
        g = ESCALA*y**((b >> i) & 1)
        l = l*l*f//g
        u = u*u*f//g+1
    return l, u


def logaritmo(x, y, largo):
    # Serie impar del logaritmo de x/y. El resto geométrico
    # parte de la primera potencia todavía no incluida.
    exige(x > y > 0)
    t = Fraction(x-y, x+y)
    g = t*t
    v = 2*t
    suma = Fraction()
    for i in range(largo):
        suma += v/(2*i+1)
        v *= g
    return suma, suma+v/((2*largo+1)*(1-g))


@lru_cache(maxsize=2)
def log_base(x):
    exige(x in (2, 3))
    a, b = logaritmo(2, 1, 84)
    if x == 2:
        return a, b
    c, d = logaritmo(3, 2, 72)
    return a+c, b+d


@lru_cache(maxsize=None)
def cociente(x, a, y, b, directo):
    # En los primeros escalones puede haber igualdad exacta,
    # como 4/3. Ninguna escala decimal representa esa razón.
    if max(a, b) <= 32:
        m, n = x**a, y**b
        exige(m > n)
        return (m-1)//(m-n)
    l, u = caja(x, a, y, b)
    exige(l > ESCALA, x, a, y, b)
    p = (ESCALA-1)//(l-ESCALA)+1
    exige((p+1)*ESCALA <= p*l and p*ESCALA > (p-1)*u, x, a, y, b, p)
    # Contraste independiente de las dos desigualdades del cociente.
    f, g = log_base(x)
    r, s = log_base(y)
    exige(logaritmo(p+1, p, 36)[1] < a*f-b*s, "inferior", a, b, p)
    exige(a*g-b*r < logaritmo(p, p-1, 36)[0], "superior", a, b, p)
    if max(a, b) <= directo:
        m, n = x**a, y**b
        exige(m > n and p == (m-1)//(m-n), "potencias", a, b)
    return p


def vecinos(h):
    exige(h > 0)
    a, r, b, s = 1, 0, 1, 1
    while a+b <= h:
        l, u = caja(2, a+b, 3, r+s)
        if l > ESCALA:
            a += b
            r += s
        else:
            exige(u < ESCALA)
            b += a
            s += r
    exige(a*s-b*r == 1 and max(a, b) <= h < a+b)
    return a, r, b, s


def cotas(h, l, directo=0):
    a, r, b, s = vecinos(h)
    q = cociente(2, a, 3, r, directo)
    t = cociente(3, s, 2, b, directo)
    m = max(q, t)
    u = 2*l+3
    return (a, r, b, s, q, t, m*h//3, (m*(759*h+7500)-1)//5000,
            (m*((6831*u-5000)*h+72500*u)-1)//(45000*u))


def cabe(h, l, n, modo):
    if not h:
        return True
    c = cotas(h, l)
    return c[6+modo] <= n and (modo != 2 or 3*c[7]+h+1 <= 1 << l)


def alcance(l, n, modo):
    # Para cada l fijo todas las restricciones son monótonas en h.
    i, j = 0, 1
    while cabe(j, l, n, modo):
        i, j = j, 2*j
    while i+1 < j:
        m = (i+j)//2
        if cabe(m, l, n, modo):
            i = m
        else:
            j = m
    exige(cabe(i, l, n, modo) and not cabe(i+1, l, n, modo))
    return i


def lecturas(archivo):
    with archivo.open(encoding="ascii") as f:
        filas = list(csv.DictReader(f))
    exige(filas)
    bits = int(filas[0]["bits"])
    exige(bits in (36, 44))
    anterior = 1 << bits
    primero = 0
    for j, fila in enumerate(filas):
        d = int(fila["altura"])
        cantidad = int(fila["firmes"])
        exige(int(fila["bits"]) == bits and d == bits+12*j)
        exige(0 <= cantidad <= anterior, fila)
        anterior = cantidad
        if cantidad:
            x = int(fila["primero"])
            exige(primero <= x < 1 << bits, fila)
            primero = x
        else:
            exige(fila["primero"] == "" and d <= 1484)
            return f"mapa_{bits}", (1 << bits)-1, d, bits+2
    raise ArithmeticError("El mapa todavía contiene prefijos firmes")


def escenarios(a):
    for f in a.mapas:
        yield lecturas(f)
    if a.externo:
        yield "demora_externa", 28*10**18, 2456, 68


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mapas", type=Path, nargs="+", required=True)
    p.add_argument("--externo", action="store_true")
    p.add_argument("--directo", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    exige(a.directo >= 0 and all(a.salida.resolve() != f.resolve() for f in a.mapas))
    filas = []
    for nombre, tope, d, l in escenarios(a):
        n = tope-d//3
        exige(2 <= d <= 301993 and l+1 <= 301993)
        for i, modo in enumerate(AJUSTES):
            ultimo = alcance(l, n, i)
            for h in (ultimo, ultimo+1):
                datos = cotas(h, l, a.directo)
                filas.append((nombre, d, n, l, modo, int(h == ultimo), h, *datos))
    with a.salida.open("w", encoding="ascii", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(("dato", "cruce", "tramo", "bits_ventana", "metodo", "cabe", "lado",
                    "a", "r", "b", "s", "q", "t", "tercios", "bloques", "ventanas"))
        w.writerows(filas)


if __name__ == "__main__":
    principal()
