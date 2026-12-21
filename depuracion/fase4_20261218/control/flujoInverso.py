"""Incrementos del precio inverso, por tres recorridos con enteros."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


def hacia_atras(k, n):
    # C_i(y) es periódico de periodo 3^i. Conservar sólo los
    # destinos necesarios o un periodo completo si es más corto.
    cifras = [0]
    for i in range(1, k+1):
        longitud = min(3**i, n << (k-i))
        m = len(cifras)
        nueva = [cifras[(2*y-1)%m] for y in range(1, longitud+1)]
        for y in range(2, longitud+1, 3):
            z = (2*y-1)//3
            nueva[y-1] = max(nueva[y-1], (1 << (i-1))+3*cifras[(z-1)%m])
        cifras = nueva
    return [(y << k)-cifras[(y-1)%len(cifras)] for y in range(1, n+1)]


def palabras(k, n):
    # Árbol de todas las palabras, sin usar el mínimo del paso anterior.
    modulo = 1 << k
    inversas = {3**i: pow(modulo, -1, 3**i) for i in range(k+1)}
    mejor = [modulo*y for y in range(n+1)]

    def visitar(i, p, c):
        if i < k:
            visitar(i+1, p, c)
            visitar(i+1, 3*p, 3*c+(1 << i))
            return
        r = c*inversas[p]%p
        for y in range(r or p, n+1, p):
            a = modulo*y-c
            if a < mejor[y]:
                mejor[y] = a

    visitar(0, 1, 0)
    return mejor[1:]


def literal(k, n):
    # Los x mayores tienen T^k x >= x/2^k > n.
    minimo = [None]*(n+1)
    for x in range(1, (n << k)+1):
        y, p = x, x
        for _ in range(k):
            if y & 1:
                y = 3*y+1
                p *= 3
            y >>= 1
        if y <= n and (minimo[y] is None or p < minimo[y]):
            minimo[y] = p
    return minimo[1:]


def resumir(d, antes, despues):
    # Encerrar el producto por redondeo a dos lados en cada factor.
    unidad = 10**32
    escala = 10**12
    inferior = superior = unidad
    maximo = Fraction(1)
    lugar = positivos = altos = 0
    assert 3*antes[0]*antes[1] == despues[0]*despues[1]
    for y, (a, b) in enumerate(zip(antes, despues, strict=True), 1):
        assert 0 < b <= 2*a and 3*2*a <= 4*b
        inferior = inferior*(2*a)//b
        superior = (superior*(2*a)+b-1)//b
        if y > 2 and 2*a > b:
            positivos += 1
            if 2*a*maximo.denominator > b*maximo.numerator:
                maximo, lugar = Fraction(2*a, b), y
        altos += 7*b < 5*(y << (d+1))
    piso = escala*inferior//unidad
    assert piso == escala*superior//unidad
    print(d, len(antes), sum(antes), sum(despues), positivos, maximo, lugar,
          altos, piso, sep=",")


def ejecutar():
    p = ArgumentParser()
    p.add_argument("--metodo", choices=("literal", "palabras", "inversa"), required=True)
    p.add_argument("--inicial", type=int, required=True)
    p.add_argument("--final", type=int, required=True)
    p.add_argument("--detalle", type=Path)
    a = p.parse_args()
    assert 1 <= a.inicial <= a.final
    if not __debug__:
        raise ValueError("No desactivar las comprobaciones de Python")
    metodo = {"inversa": hacia_atras, "literal": literal, "palabras": palabras}[a.metodo]
    print("d,tope,suma_M_d,suma_M_siguiente,aumentos_y_mayor_2,mayor_factor_y_mayor_2,"
          "primer_lugar,sobre_dos_septimos_siguiente,piso_producto_por_10^12")
    detalle = []
    for d in range(a.inicial, a.final+1):
        antes, despues = (metodo(i, 1 << d) for i in (d, d+1))
        resumir(d, antes, despues)
        if a.detalle:
            detalle.extend(f"{d},{y},{b},{c}\n" for y, (b, c) in
                           enumerate(zip(antes, despues, strict=True), 1))
    if a.detalle:
        a.detalle.write_text("".join(detalle), encoding="utf-8")


if __name__ == "__main__":
    ejecutar()
