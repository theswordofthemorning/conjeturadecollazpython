"""Prueba independiente de las dos familias de cortes con pérdida a lo sumo 2/9."""

import argparse
from bisect import bisect_left
import csv
from fractions import Fraction
from pathlib import Path


TERCIO = Fraction(1, 3)
DOS_QUINTOS = Fraction(2, 5)
MITAD = Fraction(1, 2)
OCTAVOS = Fraction(3, 8)


def exige(p, *mensaje):
    if not p:
        raise ArithmeticError(mensaje)


def normal(x):
    exige(x > 0, x)
    while x <= TERCIO:
        x *= 3
    while x > 1:
        x /= 3
    return x


def siguiente(x):
    return x*2 if x <= MITAD else x*2/3


def cortes(h):
    a = [normal(Fraction(1, 1 << j)) for j in range(1, h+2)]
    b = [normal(DOS_QUINTOS / (1 << j)) for j in range(h)]
    puntos = sorted(a+b)
    exige(len(set(puntos)) == 2*h+1, h)
    return puntos


def guia(x, e):
    v, xs = 0, [x]
    for j in range(e):
        if xs[-1] > MITAD:
            v |= 1 << j
        xs.append(siguiente(xs[-1]))
    return v | (1 << e), xs


def cambios(e, x):
    """Palabras en orden temporal desde el bit bajo. El último paso tiene índice e."""
    v, r = guia(x, e)
    palabra10 = (v | (1 << (e-1))) ^ (1 << e)
    palabra11 = v | (1 << (e-1))
    salida = {v, palabra10, palabra11}
    for j in range(e-1):
        if r[j] > MITAD:
            continue
        exige(v >> j & 3 == 2, e, j, v)
        corto = v ^ (3 << j)
        salida.add(corto)
        if j+2 < e and r[e-1] <= MITAD:
            salida.add(corto | (1 << (e-1)))
        if j+2 == e:
            salida.add(v | (1 << j))
        if r[j] <= DOS_QUINTOS and (j+2 == e or r[j] > OCTAVOS):
            exige(v >> j & 7 == 6, j, e, v)
            salida.add(v ^ (5 << j))
    return salida


def predice(h, x):
    return frozenset(v >> 2 for v in cambios(h+1, x))


def tabla(h):
    fechas = cortes(h)
    letras = [predice(h, x) for x in fechas]
    exige(len(set(letras)) == len(fechas), "repetida", h)
    exige(predice(h, Fraction(1)) == letras[0], "cierre", h)
    largo = max(b/a for a, b in zip([fechas[-1]/3]+fechas[:-1], fechas, strict=True))
    exige(largo <= Fraction(5, 4), h, largo)
    for j, (x, t) in enumerate(zip(fechas, letras, strict=True)):
        anterior = fechas[j-1]/3 if not j else fechas[j-1]
        interior = normal((anterior+x)/2)
        exige(predice(h, interior) == t, h, x, t)
        exige(all(v%2 for v in t) == (DOS_QUINTOS < x <= MITAD), h, x, t)
        if h >= 4:
            proyeccion = frozenset(v >> 1 for v in t)
            exige(proyeccion == predice(h-1, siguiente(x)), h, x, proyeccion)
            exige(recursion(h, x, proyeccion) == t, h, x, "regla", recursion(h, x, proyeccion) ^ t)
    return fechas, letras


def ubica(puntos, x):
    return bisect_left(puntos, x) % len(puntos)


def cruza(fechas, letras, previas):
    """Comparar con los CSV independientes que dejan más de dos pasos libres."""
    limite, extremo, giro = previas
    cortes_anteriores = [normal(t*(1 << giro)) for t in limite]
    for x in sorted(set([*fechas, *cortes_anteriores, Fraction(1)])):
        vieja = ubica(limite, normal(x / (1 << giro)))
        nueva = ubica(fechas, x)
        exige(extremo[vieja] == letras[nueva], giro, x, vieja, nueva)


def origenes(h):
    """Cálculo directo de los 2^(h+2) orígenes y el mayor inicio de fase para cada uno."""
    n = h+2
    registros, indices = [], {}
    tres = [3**i for i in range(n+1)]
    for z in range(1 << n):
        x, w, p, num, den = z, 0, 0, 1, 1
        for j in range(n):
            if j == 2:
                y = x%(1 << h)
            if (num << j) > den*tres[w]:
                num, den = tres[w], 1 << j
            if x%2:
                p |= 1 << j
                w += 1
                x = (3*x+1)//2
            else:
                x //= 2
        if num*3 > den:
            valor = ((1 << n)*x-z*tres[w])*tres[n-w]
            registros.append((Fraction(num, den), valor, p))
        exige(y not in indices or indices[y] == p >> 2, z, p, y)
        indices[y] = p >> 2
    exige(len(set(indices.values())) == 1 << h, h)
    return registros, indices


def literal(h, datos, fechas, letras):
    """En cada guía comprobar todo cambio de pertenencia, hasta en la igualdad."""
    registros, indices = datos
    topes = sorted({x for x, _, _ in registros} | set(fechas) | {Fraction(1)})
    n = h+2
    inicio, controles = TERCIO, 0
    for fin in topes:
        vivos = [(p, v) for x, v, p in registros if x >= fin]
        mayor = max(v for _, v in vivos)
        pasos = {fin}
        for _, v in vivos:
            if v < mayor:
                t = Fraction(2*3**n, 9*(mayor-v))
                if inicio < t < fin:
                    pasos.add(t)
        for x in pasos:
            reales = {p for p, v in vivos if 9*x.numerator*(mayor-v) <= x.denominator*2*3**n}
            pred = cambios(n-1, x)
            exige(reales == pred, h, x, "palabras", reales ^ pred)
            finales = frozenset(p >> 2 for p in reales)
            exige(letras[ubica(fechas, x)] == finales, h, x, "tablas")
            controles += 1
        inicio = fin
    return controles, indices


def otro_control(h, entrada, indices):
    pesos = []
    niveles = []
    with (entrada/"CodexBAvocetasFinales.csv").open(encoding="utf8") as f:
        fila = next(d for d in csv.DictReader(f) if d["perdida"] == "2/9" and int(d["final"]) == h)
        giro = int(fila["ajustables"])-2
    with (entrada/"CodexBAvocetasTablasDeFinales.csv").open(encoding="utf8") as f:
        for d in csv.DictReader(f):
            if d["perdida"] == "2/9" and int(d["final"]) == h:
                bits = int(d["tabla"], 16)
                pesos.append(frozenset(p for y, p in indices.items() if bits >> y & 1))
                niveles.append(Fraction(d["hasta_incluido"]))
    exige(niveles and niveles[-1] == 1, h)
    return niveles, pesos, giro


def ventanal(h, fechas, pasos):
    """Probar una vuelta entera de fase inicial. Se trasladan todos los cortes."""
    anteriores = set()
    for j in range(pasos):
        for t in fechas:
            anteriores.add(normal(t/(1 << j)))
    exige(anteriores == set(cortes(h+pasos-1)), h, pasos)
    bloques, menor, peor = set(), len(fechas)+1, None
    for x in sorted(anteriores):
        v = x
        palabra = []
        for _ in range(pasos):
            palabra.append(ubica(fechas, v))
            v = siguiente(v)
        bloques.add(tuple(palabra))
        cantidad = len(set(palabra))
        if cantidad < menor:
            menor, peor = cantidad, x
    exige(len(bloques) == 2*(h+pasos)-1, h, pasos)
    return {"largo_final": h, "tablas": len(fechas), "plazo": pasos,
            "bloques": len(bloques), "minimo_vistas": menor, "fase": peor}


def recursion(h, x, posteriores):
    """Añadir un bit al final observado por su izquierda a partir de la tabla más corta."""
    u = siguiente(x)
    v = siguiente(u)
    w = siguiente(v)
    maxima, _ = guia(w, h-2)
    if v > MITAD:
        posibles = {(p << 1)+1 for p in posteriores}
        if u <= DOS_QUINTOS*2:
            posibles.add(maxima << 1)
        if u <= MITAD:
            posibles.add((maxima | (1 << (h-3))) << 1)
        return posibles
    posibles = set()
    for p in posteriores:
        saldo, falta = 0, False
        for j in range(h-2):
            saldo += ((p >> j) & 1) - ((maxima >> j) & 1)
            if saldo < 0:
                falta = True
                break
        posibles.add((p << 1) + int(falta))
    return posibles


def a_resto(p, h):
    e = w = 0
    for j in range(h):
        if (p >> j) & 1:
            e = 3*e + (1 << j)
            w += 1
    return (-e*pow(3**w, -1, 1 << h))%(1 << h)


def calendario(fechas):
    # Coordenada u = R_(i-1). El corte en u=1 cuenta una sola vez.
    limites = sorted(siguiente(x) for x in fechas)
    exige(limites[-1] == 1, limites[-1])
    return min((c/a, a, c) for a, c in zip([TERCIO]+limites[:-1], limites, strict=True))


def retorno(q):
    """Comprobar el certificado de R1714 por comparación de potencias."""
    a, r, b, s = 1, 0, 1, 1
    p, t = q.as_integer_ratio()
    exige(1 < q <= 3, q)
    while True:
        m, n, u, v = 1 << a, 3**r, 3**s, 1 << b
        exige(a*s-b*r == 1 and m > n and u > v and t*m*u >= p*n*v, q, a, r, b, s)
        if t*m < p*n and t*u < p*v:
            break
        if m*v > u*n:
            a += b
            r += s
        else:
            b += a
            s += r
    return a, r, b, s, max(a, b) if t*m*u == p*n*v else a+b


def guarda(ruta, datos):
    with ruta.open("x", encoding="utf8", newline="") as f:
        t = csv.DictWriter(f, fieldnames=datos[0], lineterminator="\n")
        t.writeheader()
        t.writerows(datos)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--literal", type=int, required=True)
    p.add_argument("--maximo", type=int, required=True)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--final", type=int, required=True, help="largo fijo al ensayar bloques")
    p.add_argument("--entrada", type=Path, required=True, help="directorio con los dos CSV de contraste")
    p.add_argument("--salida", type=Path, required=True)
    op = p.parse_args()
    if not 3 <= op.literal <= min(op.maximo, 10) or not 3 <= op.final <= op.maximo or min(op.bloques) < 1:
        p.error("revisar los largos del control y los bloques")
    op.salida.mkdir(exist_ok=True)
    alcance, celdas, bloques = [], [], []
    for h in range(3, op.maximo+1):
        fechas, letras = tabla(h)
        puntos = sorted((siguiente(t), w) for t, w in zip(fechas, letras, strict=True))
        pruebas = None
        if h <= op.literal:
            pruebas, datos = literal(h, origenes(h), fechas, letras)
            cruza(fechas, letras, otro_control(h, op.entrada, datos))
            exige(all(a_resto(p, h) == y for y, p in datos.items()), h)
        q, izq, der = calendario(fechas)
        a, r, b, s, espera = retorno(q)
        union = set().union(*letras)
        alcance.append(dict(final=h, tablas=len(letras), minimo=min(map(len, letras)),
                            maximo=max(map(len, letras)), finales_posibles=len(union),
                            desde_excluido=izq, hasta_incluido=der, razon=q, a=a, r=r,
                            b=b, s=s, espera=espera, controles_literales=pruebas))
        if h <= op.literal:
            z = TERCIO
            for t, w in puntos:
                celdas.append(dict(final=h, desde_excluido=z, hasta_incluido=t,
                                   cantidad=len(w), restos=" ".join(map(str, sorted(a_resto(p, h) for p in w)))))
                z = t
        if h == op.final:
            for j in sorted(set(op.bloques)):
                bloques.append(ventanal(h, fechas, j))
    guarda(op.salida/"calendario.csv", alcance)
    guarda(op.salida/"restos.csv", celdas)
    guarda(op.salida/"bloques.csv", bloques)


if __name__ == "__main__":
    main()
