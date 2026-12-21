"""Acotar por residuo las reuniones tempranas y las dos salidas."""
from argparse import ArgumentParser
from csv import reader
from fractions import Fraction
from pathlib import Path


def leer(tabla, M, E):
    datos = [None]*(2*E*M)
    with tabla.open(encoding="utf-8") as entrada:
        for i, fila in enumerate(entrada):
            e, p, z, bajo, alto = map(int, fila.split())
            assert 0 <= bajo <= alto
            assert i == ((E-1-e)*2+p+1)*M+z
            assert 0 <= e < E and 0 <= z < M and p in (-1, 0)
            datos[(e*2-p)*M+z] = bajo, alto
    assert None not in datos
    return datos


def marcas(nombre, E, corte):
    puntos, cola = [], Fraction(1, 2**corte)
    with nombre.open(encoding="utf-8") as f:
        tabla = reader(f)
        assert next(tabla) == ["m", "e", "j"]
        for fila in tabla:
            m, e, j = map(int, fila)
            assert e < corte
            if e < E:
                assert j <= 16
                puntos.append((e, m))
            else:
                cola += Fraction(1, 4**e)
    assert puntos[0] == (0, 1)
    return puntos, cola


def combinar(x, C, E, datos, puntos, D):
    # D = unidad * 9 * 4^E. A la izquierda se conocen K-1 cifras
    # y se promedian las tres extensiones. A la derecha se conocen K.
    A, R, a, r = 0, 0, 0, 0
    for e, m in puntos:
        v = (1 << e)*(x+1)
        k = e*6*C+(v-m) % C
        l, h = datos[k]
        u, w = datos[k+C]
        b, t = datos[k+2*C]
        escala = 4**(E-e)
        l, h = 3*(l+u+b)*escala, 3*(h+w+t)*escala
        u, w = datos[(e*2+1)*3*C+(3*v-m) % (3*C)]
        u, w = u*escala, w*escala
        if m == 1:
            cero = l, h
        a, A = max(a, l), min(D, A+h)
        r, R = max(r, u), min(D, R+w)
    assert 0 <= a <= A <= D and 0 <= r <= R <= D
    return (*cero, a, A, r, R, max(a, r), min(D, A+R),
            D-A+max(0, r-A), D-a+min(D-a, R))


def imprimir(r, total, factor, cola):
    p = [Fraction(n, factor) for n in total]
    p[3] += 9*cola
    p[5] += 3*cola
    p[7] += 12*cola
    p[8] = p[8]/2-9*cola
    p[9] = (p[9]+3*cola)/2
    fila = [r, r % 9]
    for i, f in enumerate(p):
        x = 10**9*f
        valor = -(-x.numerator//x.denominator) if i % 2 else x.numerator//x.denominator
        fila.append(max(0, min(10**9, valor)))
    print(*fila, sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", required=True, type=Path)
    parser.add_argument("--marcas", required=True, type=Path)
    parser.add_argument("--padres", required=True, type=int, nargs="+")
    for nombre in ("tritos", "pares", "unidad", "tope"):
        parser.add_argument("--"+nombre, type=int, required=True)
    op = parser.parse_args()
    assert 3 <= op.tritos <= 10 and 1 <= op.pares <= op.tope
    assert all(0 < r < 589824 and (r+1) % 65536 == 0 for r in op.padres)
    C = 3**(op.tritos-1)
    D = op.unidad*9*4**op.pares
    datos = leer(op.tabla, 3*C, op.pares)
    puntos, cola = marcas(op.marcas, op.pares, op.tope)
    assert cola < Fraction(1, 10**7)
    print("padre,resto9,cero_inf,cero_sup,A_inf,A_sup,R_inf,R_sup,B_inf,B_sup,salto_inf,salto_sup")
    for padre in op.padres:
        suma = [0]*10
        for x in range(padre % 9, C, 9):
            fila = combinar(x, C, op.pares, datos, puntos, D)
            suma = [u+v for u, v in zip(suma, fila, strict=True)]
        imprimir(padre, suma, D*(C//9), cola)


if __name__ == "__main__":
    main()
