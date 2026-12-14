"""Segundo cómputo por columnas de bits sobre un período completo de Z impar."""

import argparse
from itertools import zip_longest


def constante(n, mascara):
    assert n >= 0
    return [mascara if n >> i & 1 else 0 for i in range(n.bit_length())]


def sumar(a, b, acarreo=0):
    salida = []
    for u, v in zip_longest(a, b, fillvalue=0):
        salida.append(u ^ v ^ acarreo)
        acarreo = (u & v) | ((u ^ v) & acarreo)
    if acarreo:
        salida.append(acarreo)
    return salida


def perfil(A, j):
    # Obtener los centros y los pesos por la dinámica firmada del atajo.
    n = (1-27*9**j)//4
    peso = 2*j
    for _ in range(A):
        peso += n & 1
        n = (3*n+1)//2 if n & 1 else n//2
    return n, peso


def evaluar(B, centro, ventaja, mascara, variable):
    # Z=2^B+1+2i, 0≤i<2^(B-1). La variable empieza con las columnas de 2i.
    n = variable
    for _ in range(ventaja):
        n = sumar(n, [0]+n)
    n = sumar(n, constante((2**B+1)*3**ventaja+centro, mascara))
    peso = constante(ventaja, mascara)
    for _ in range(B):
        impar = n[0]
        peso = sumar(peso, [], impar)
        # Para n impar, T(n)=suelo(n/2)+n+1.
        n = sumar(n[1:], [b & impar for b in n], impar)
    return n, peso


def contar(A, B):
    ramas = [perfil(A, d) for d in range(8)]
    posibles = [(y, s) for y, s in ramas if abs(s-ramas[0][1]) <= B]
    piso = min(s for y, s in posibles)
    periodo = 2**(B-1)
    mascara = 2**periodo-1
    variable = [0]
    for j in range(B-1):
        ancho = 2**j
        variable.append((mascara//(2**ancho+1)) << ancho)
    salida = 0
    for j, (y, s) in enumerate(posibles):
        actual = evaluar(B, y, s-piso, mascara, variable)
        if j == 0:
            origen = actual
        else:
            distintos = 0
            for a, b in zip(origen, actual):
                for u, v in zip_longest(a, b, fillvalue=0):
                    distintos |= u ^ v
            salida |= mascara ^ distintos
    return salida.bit_count()


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--evidencia", required=True)
    args = opciones.parse_args()
    if not __debug__:
        opciones.error("Activar aserciones")
    with open(args.evidencia, encoding="utf-8") as entrada:
        next(entrada)
        for linea in entrada:
            A, B, total, periodo = map(int, linea.split()[:4])
            assert A >= 132 and B >= 8 and periodo == 2**(B-1)
            valor = contar(A, B)
            assert valor == total, (A, B, valor, total)
            print(A, B, valor, periodo)
