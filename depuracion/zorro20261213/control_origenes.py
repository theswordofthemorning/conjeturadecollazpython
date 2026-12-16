"""Contraste por prefijos, inversión y recorridos literales de las dos columnas."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from contraste_huellas import ampliar
from control_quince_doble import exigir, t, valores
from origenes_residuos import comprobar, con_bajadas, directo, precio


def iterar(a, j):
    for _ in range(j):
        a = t(a)
    return a


def invertir(m, J):
    actual = {m}
    mejor = None
    for j in range(J+1):
        nuevos = set()
        for z in actual:
            if z % 9 == 2:
                mejor = min(z, mejor) if mejor else z
            if z % 81 == 20:
                x = (z-2)//9
                mejor = min(x, mejor) if mejor else x
            nuevos.add(2*z)
            if z % 3 == 2:
                nuevos.add((2*z-1)//3)
        actual = nuevos
        yield mejor


def referencias():
    for m, limite, reloj, huellas in ((25, 22, 85, False), (85, 50, 108, False),
                                       (88, 78, 108, True)):
        pasos = 0
        for l in range(limite):
            for a in valores(l):
                for j in range(reloj+1):
                    exigir(m not in (ampliar({a}) if huellas else {a}), (m, l, j))
                    if a in (1, 2):
                        pasos += j
                        break
                    a = t(a)
                else:
                    raise ValueError((m, l))
        print("Referencia", m, limite, pasos)
    exigir(25 in ampliar({101}) and 88 in ampliar({704}), "bajadas")
    for J in (0, 1, 5, 10, 15):
        for u in (0, 1, 23, 10**25):
            for m, c, i in ((25+81*3**J*u, 200+648*3**J*u, 3),
                            (85+81*3**J*u, 452+432*3**J*u, 4)):
                exigir(iterar(c, i) == m, (J, m))
                # Desde 170 quedan sólo pares. Antes, el sufijo a 85 gasta un impar.
                for r in range(3 if i == 4 else 0, i+1):
                    z = iterar(c, r)
                    for a in invertir(z, J):
                        exigir(a is None or a >= c, (J, m, z, a))
    for u in (0, 1, 2, 7, 10**25):
        m = 265720+531441*u
        for z, j in ((m, 5), (2*m, 4)):
            costos = list(invertir(z, j+4))
            exigir(costos[:j] == [None]*j, costos)
            exigir(costos[j:] == [precio(m, n) for n in range(5)], costos)
        m = 3280+6**18*u
        for j in range(7):
            b, i, palabra = con_bajadas(m, j)
            exigir(b == precio(m, 1+max(0, j-4)), (m, j, palabra))
            exigir(m in ampliar({iterar(b, i)}), (m, b))
    # Frontera del presupuesto cero de impares. El sufijo a 1948 usa uno.
    exigir(valores(128) == (1154, 10388) and iterar(10388, 4) == 1948, 128)
    exigir(1948 == 85+81*23 and 10388 == 452+432*23, 23)
    print("Control de familias correcto")


def adelante(M, J):
    # El coste que se registra por ambos lados es siempre x_l.
    d, h = {}, {}
    for l in range((32*M-2)//9+1):
        x, y = valores(l)
        for z in (x, y):
            for j in range(J+1):
                if z <= M and z % 3:
                    d.setdefault((z, j), x)
                if 3*x <= 64*M:
                    for a in ampliar({z}):
                        if a <= M and a % 3:
                            h.setdefault((a, j), x)
                z = t(z)
    return d, h


def controlar(M, salida):
    J = 10
    d, h = adelante(M, J)
    datos = [dict() for _ in range(J+1)]
    for m in range(1, M+1):
        if not m % 3:
            continue
        a = b = 32*M+1
        for j, esperado in enumerate(invertir(m, J)):
            a = min(a, d.get((m, j), a))
            b = min(b, h.get((m, j), b))
            exigir(a == (esperado or 32*M+1), (m, j, a, esperado))
            exigir(b <= a, (m, j, a, b))
            w = directo(m, j)
            if w:
                x, i = w
                exigir(x % 9 == 2 and a <= x and i <= j and iterar(x, i) == m, (m, j, w))
            if j >= 5:
                n = j-5
                exigir(w and x <= max(8*m, Fraction(32*2**n*m, 3**n)), (m, j, w))
            x, i, ruta = con_bajadas(m, j)
            n = max(0, j-4)
            exigir(b <= x <= max(8*m, Fraction(64*2**n*m, 3**(n+1))), (m, j, x))
            exigir(x % 9 == 2 and i <= j, (m, j, x))
            z = iterar(x, i)
            for op in ruta:
                if op == "D":
                    exigir(z > 1 and z % 4 == 1, z)
                    z = (3*z+1)//4
                else:
                    exigir(op == "P" and not z % 2, z)
                    z //= 2
            exigir(z == m, (m, j, x, ruta))
            datos[j][m] = a, b
    with salida.open("w", encoding="utf-8", newline="\n") as f:
        for j, pares in enumerate(datos):
            casos = [(a <= 8*m, b <= 8*m) for m, (a, b) in pares.items()]
            fila = dict(serie="ocho_origenes", fecha="2026-12-16", indice=M, plazo=j,
                        total=len(casos), formula=sum(a for a, b in casos),
                        copa=sum(b for a, b in casos), ambas=sum(a and b for a, b in casos))
            if M >= 3280:
                exigir(pares[88][1] == 704, j)
                if j <= 6:
                    exigir(pares[3280][1] == precio(3280, 1+max(0, j-4)), j)
            print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=f)
            print(j, fila["total"], fila["formula"], fila["copa"],
                  max(Fraction(b, m) for m, (a, b) in pares.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximo", type=int)
    parser.add_argument("salida", type=Path)
    args = parser.parse_args()
    if args.maximo < 1:
        parser.error("máximo no positivo")
    comprobar()
    referencias()
    controlar(args.maximo, args.salida)
