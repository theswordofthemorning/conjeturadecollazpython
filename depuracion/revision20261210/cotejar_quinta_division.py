"""Pesos inversos exactos y primeros vecinos de la quinta división."""
import argparse
from fractions import Fraction
from itertools import product

from cotejar_fases import paso


DISTANCIAS = (13, 14, 15, 30, 31, 33, 35)


def modelo(z, pasos):
    x, impares = -z, 0
    for _ in range(pasos):
        impares += x%2
        x = paso(x)
    return -x, impares


def masas(tope, limite):
    pesos = [Fraction(0) for _ in range(3)]
    peor = 0
    altura = 5
    for z in range(1, tope+1, 2):
        x = -z
        impares = pasos = 0
        vistos = set()
        while x not in (-5, -1, -17) and x not in vistos:
            if pasos >= limite:
                raise ValueError(f"Falta certificar el origen {z} antes del límite {limite}.")
            vistos.add(x)
            altura = max(altura, -x)
            impares += x%2
            x = paso(x)
            pasos += 1
        peor = max(peor, pasos)
        if x != -5 or z == 5 or impares%2:
            continue
        d = pasos-3*(impares//2)
        assert d >= 1 and z <= 5*2**d
        resto = (5*pow(2, d, 3)-z)%3
        pesos[resto] += Fraction(1, 4**d)
    corto = (3*pesos[1]+12*pesos[2])/5
    # Árbol inverso de primeras llegadas a 5 con los límites exactos del censo directo.
    inversas = [Fraction(0) for _ in range(3)]
    pendientes = [(5, 0, 0)]
    while pendientes:
        x, j, q = pendientes.pop()
        if x != 5 and x%2 and x <= tope and q%2 == 0:
            d = j-3*(q//2)
            inversas[(5*pow(2, d, 3)-x)%3] += Fraction(1, 4**d)
        if j == peor:
            continue
        if 2*x <= altura:
            pendientes.append((2*x, j+1, q))
        padre, resto = divmod(2*x+1, 3)
        if resto == 0 and padre != 5 and padre <= altura:
            pendientes.append((padre, j+1, q+1))
    assert pesos == inversas
    return corto, peor, altura


def sufijos(k):
    palabras = []
    for bits in product((0, 1), repeat=k):
        aditivo = impares = 0
        for i, bit in enumerate(bits):
            if bit:
                aditivo = 3*aditivo+2**i
                impares += 1
        v, resto = divmod(5+aditivo, 3**impares)
        if resto == 0:
            palabras.append((v, impares, ''.join(map(str,bits))))
    return palabras


def auditar_vecinos():
    ciclos = {1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
    assert all(-paso(-x) in ciclos for x in ciclos)
    for k in (4, 5):
        palabras = sufijos(k)
        if k == 4:
            assert set((v, l) for v, l, _ in palabras) == {(5,0),(2,1),(3,1)}
        admitidos = []
        for z in range(6, 76):
            v, s = modelo(z, 90)
            assert v in ciclos
            if any(destino == v and s+l == 60 for destino, l, _ in palabras):
                admitidos.append(z-5)
        assert admitidos == (list(DISTANCIAS) if k == 5 else [])
    print("Cuatro divisiones: ningún origen equilibrado menor. Quinta:", DISTANCIAS)


def comprobar_fisicos(b):
    modulo = 2**(3*b+5)
    u = 5*pow(9**b, -1, 32)%32
    m = (u << (3*b))-5
    m += modulo*((-m*pow(modulo, -1, 3))%3)
    assert m%3 == 0
    for d in (0, *DISTANCIAS):
        x, s = m-d, 0
        for j in range(1, 3*b+6):
            s += x%2
            x = paso(x)
            if d == 0:
                assert x >= m
            elif j == 3*b+4:
                assert (x,s) != antes
            elif j == 3*b+5:
                assert (x,s) == cita
            if d == 0 and j == 3*b+4:
                antes = x, s
        if d == 0:
            cita = x, s
    print(f"b={b} primera cita equilibrada en {3*b+5}, siete vecinos comprobados.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tope-raices", type=int, required=True)
    p.add_argument("--tope-pasos", type=int, required=True)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    args = p.parse_args()
    if min(args.tope_raices, args.tope_pasos) < 1 or min(args.bloques) < 30:
        p.error("Se requieren topes positivos y b≥30.")
    auditar_vecinos()
    corto, peor, altura = masas(args.tope_raices, args.tope_pasos)
    cola = Fraction(60, args.tope_raices)
    extras = 6*13*Fraction(45,14)**2*Fraction(49,50)**600
    minimo = (1-corto-cola-extras)*10**6 // 1
    print(f"Raíces hasta {args.tope_raices}, máximo de pasos de clasificación={peor}, "
          f"altura={altura}, suma directa e inversa={corto}, cola≤{cola}.")
    print(f"Desde b=300, supervivencia antes de la quinta división ≥{minimo} por millón.")
    for b in args.bloques:
        comprobar_fisicos(b)
