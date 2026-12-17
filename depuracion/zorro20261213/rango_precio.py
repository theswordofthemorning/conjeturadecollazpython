"""Conteos por congruencias de las tres primeras familias de precio H(m)/m."""
import argparse
from fractions import Fraction

# Para cada familia, m=(a*n+b)/d en el residuo ternario y con el filtro binario.
FAMILIAS = (
    (18, 13, 1, 1, (0,)),
    (16, 11, 1, 9, (1, 2, 4, 5, 7)),
    (128, 83, 9, 81, (8, 26, 35, 53, 62)),
)


def progresion(tope, residuo, modulo):
    return max(0, 1+(tope-residuo)//modulo)


def terminales(x):
    total = 0
    for r in range(2, (x+1).bit_length()):
        v = (x+1) >> r
        u = 1 if r % 2 else 3
        total += progresion(v, u, 4)-progresion(v//3, 3*u % 4, 4)
    return total


def indices(familia, n):
    """Índices de la familia en [0,n]. Familia 0, 1, 2 en orden de precio."""
    if n < 0:
        return 0
    _, _, _, modulo, residuos = FAMILIAS[familia]
    total = sum(progresion(n, u, modulo) for u in residuos)
    derecha = 0
    for r in range(2, (9*n+7).bit_length()+1):
        # 9i+7 ≡ u*2^(r-1) módulo 2^(r+1) para d_i terminal.
        paso = 1 << (r+1)
        v = ((1 if r % 2 else 3) << (r-1))-7
        base = ((v+paso*((-v*pow(paso, -1, 9)) % 9))//9) % paso
        largo = (n-base)//paso
        if largo < 0:
            continue
        inverso = pow(paso, -1, modulo)
        derecha += sum(progresion(largo, (u-base)*inverso % modulo, modulo)
                       for u in residuos)
    return derecha if familia == 0 else total-derecha


def limite(familia, x):
    a, b, d, _, _ = FAMILIAS[familia]
    return (d*x-b)//a


def familias(x):
    return tuple(indices(i, limite(i, x)) for i in range(3))


def sin_cierres(x, techo):
    """Devuelve N(X,M)−E(M) sin decidir si hay ciclos ajenos al 1."""
    if not 1 <= x <= techo or 9*techo > 16*x+8:
        raise ValueError('Se necesita 1 ≤ X ≤ M y 9M ≤ 16X+8')
    n = (techo-17)//24
    suma = terminales(x)-(n+1)
    for i in range(3):
        j = limite(i, x)
        if j < n:
            suma += indices(i, n)-indices(i, j)
    return suma


def seleccion(x, puesto):
    """Posición desde 1 entre terminales hasta X. None fuera de las tres familias."""
    if not 1 <= puesto <= terminales(x):
        raise ValueError('Puesto fuera de muestra')
    for i, cantidad in enumerate(familias(x)):
        if puesto > cantidad:
            puesto -= cantidad
            continue
        if i != 0:
            puesto = cantidad+1-puesto
        izq, der = -1, limite(i, x)
        while der-izq > 1:
            medio = (izq+der)//2
            if indices(i, medio) < puesto:
                izq = medio
            else:
                der = medio
        a, b, d, _, _ = FAMILIAS[i]
        m = (a*der+b)//d
        return m, Fraction(24*der+17, m)
    return None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hasta', required=True, type=int)
    p.add_argument('--techo', type=int)
    p.add_argument('--puesto', type=int)
    a = p.parse_args()
    x = a.hasta
    if x < 1:
        p.error('Se necesita X ≥ 1')
    u = terminales(x)
    print('terminales', u, 'familias', familias(x))
    if a.techo is not None:
        print('N(X,M)−E(M)', sin_cierres(x, a.techo))
    if a.puesto is not None or u:
        puesto = (u+1)//2 if a.puesto is None else a.puesto
        valor = seleccion(x, puesto)
        if valor:
            print('puesto', puesto, 'm', valor[0], 'H/m', valor[1])
        else:
            print('puesto', puesto, 'fuera de las tres familias')


if __name__ == '__main__':
    main()
