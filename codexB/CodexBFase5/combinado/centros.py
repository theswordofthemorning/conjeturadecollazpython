"""Corte de centros de F4-299 para un solo destino, sin restringir el reloj final.

Lee exclusiones verificadas por separado en la fecha J con reloj rival hasta J+299.
No presupone la clasificación por F4-302. Los pesos son de entradas
impares y el parámetro del traslado comienza en cero.
"""

import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path

U = 189


def comprobar(ok, detalle):
    if not ok:
        raise ValueError(detalle)


def salto(n, pasos):
    w = 0
    for _ in range(pasos):
        w += n & 1
        n = n//2 if n%2 == 0 else (3*n+1)//2
    return n, w


def bloques(bits):
    lista = []
    for r in range(1 << bits):
        z, w = salto(r, bits)
        lista.append((3**w, z, w))
    return lista


def limites(z, p, d, J):
    # R = 2^d*z/3^p. lambda = 2^(d-J)/3^189.
    # c impar en [R-p*lambda/3, R]. Todo sitio de c es >= x-p/3.
    q = 3**p
    r = z << d
    bajo = -(((p*3**(p-U) << (d-J))-3*r)//(3*q))
    alto = r//q
    return bajo | 1, alto


def comprueba_centro(y, d, p, z, J):
    w = 0
    for i in range(d):
        if 2**i*3**U > 2**(d-J)*3**w:
            return False
        w += y%2
        y = (3*y+1)//2 if y%2 else y//2
    return y == z and w == p


def centros(x, z, p, d, tabla, bits, J):
    desde, hasta = limites(z, p, d, J)
    piso = x-p//3
    comprobar(desde > 0, (x, d))
    mascara = 2**bits-1
    enteros, resto = divmod(d, bits)
    activos = []
    for y in range(desde, hasta+1, 2):
        v, w = y, 0
        for _ in range(enteros):
            a, b, e = tabla[v & mascara]
            v = a*(v >> bits)+b
            w += e
            if v < piso or w > p:
                break
        else:
            f, t = salto(v, resto)
            if w+t == p and f == z and comprueba_centro(y, d, p, z, J):
                activos.append(str(y))
    return len(range(desde, hasta+1, 2)), activos


def cuenta(x, tabla, bits, niveles, J):
    K = J+299
    z, w = salto(x, J)
    p = w+U
    comprobar(2**J < 3**w and p <= 876 and x > 10499041, ("altura", x, w))
    # Al variar J se aumenta el corte si los siete niveles fijos
    # no bastarían para reservar un octavo aun sin centros.
    while 4*3**(2*U) + p*3**U*2**(300+niveles) >= 21*2**(2*(300+niveles)-3):
        niveles += 1
    masa = Fraction()
    probados = 0
    hallados = []
    for i in range(niveles):
        d = K+1+i
        numero, lista = centros(x, z, p, d, tabla, bits, J)
        probados += numero
        if lista:
            hallados.append([d, lista])
            masa += len(lista)*Fraction(3**U, 2**(d-J))**2
    precio = Fraction(2**(K+1+niveles-J), 3**U)
    cola = Fraction(4, 3)/precio**2 + Fraction(p, 3)/precio
    margen = 1-masa-cola
    return dict(peso=w, p=p, desde=K+1, niveles=niveles, impares=probados,
                centros=hallados, margen_n=str(margen.numerator), margen_d=str(margen.denominator))


def enumerar(entradas, salida, bits, niveles):
    comprobar(2**299 < 3**U < 2**300, "corte de precio")
    comprobar(1 <= bits <= 20 and niveles >= 1, "parámetros no válidos")
    tabla = bloques(bits)
    subtotal, numero, total, minimo = 0, 0, 0, Fraction(1)
    with entradas.open(encoding="utf-8") as f, salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", compresslevel=6, mtime=0) as archivo:
            for linea in f:
                r, x, J, b, t, ensayos = json.loads(linea)
                res = cuenta(int(x), tabla, bits, niveles, J)
                margen = Fraction(int(res["margen_n"]), int(res["margen_d"]))
                if margen <= 0:
                    print("Requiere otra estimación", r, res["centros"])
                minimo = min(margen, minimo)
                numero += 1
                subtotal += res["impares"]
                total += sum(len(a) for d, a in res["centros"])
                archivo.write((json.dumps([r, x, J, b, t, ensayos, res], separators=(",", ":"))+"\n").encode())
                if numero%500 == 0:
                    print("Filas", numero, "centros", total, "piso en millonésimas", int(minimo*10**6),
                          flush=True)
    print("Casos", numero, "impares", subtotal, "centros", total, "mínimo", minimo)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--entradas", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--niveles", type=int, required=True)
    args = p.parse_args()
    enumerar(args.entradas, args.salida, args.bits, args.niveles)
