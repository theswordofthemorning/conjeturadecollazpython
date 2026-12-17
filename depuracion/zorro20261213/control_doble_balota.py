"""Cuenta con barreras de dos tercios en ambos sentidos."""
import argparse
from collections import Counter
from math import comb

from control_regreso_total import exigir, paso


def formula(n, w):
    total = comb(n, w)
    buenas, resto = divmod(max(0, 3*w-2*n+1)*total, w+1)
    exigir(resto == 0, (n, w))
    return buenas


def bilateral(n, w):
    # El saldo 3r-2i ha de estar entre cero y el saldo final.
    tope = 3*w-2*n
    if tope < 0:
        return 0
    tabla = {0: 1}
    for _ in range(n):
        nueva = Counter()
        for saldo, masa in tabla.items():
            for hijo in (saldo+1, saldo-2):
                if 0 <= hijo <= tope:
                    nueva[hijo] += masa
        tabla = nueva
    return tabla.get(tope, 0)


def vale(letras):
    saldo = 0
    for bit in letras:
        saldo += 3*bit-2
        if saldo < 0:
            return False
    return True


def enumerar(n, a, b):
    izquierdas = Counter()
    derechas = Counter()
    ambas = Counter()
    palabras = set()
    for i in range(1 << n):
        x = a+b*i
        bits = []
        for _ in range(n):
            bits.append(x % 2)
            x = paso(x)
        palabras.add(tuple(bits))
        peso = sum(bits)
        p, q = vale(bits), vale(reversed(bits))
        izquierdas[peso] += p
        derechas[peso] += q
        ambas[peso] += p and q
    exigir(len(palabras) == 1 << n, (n, a, b))
    for w in range(n+1):
        exigir(izquierdas[w] == derechas[w] == formula(n, w), (n, w))
        exigir(ambas[w] == bilateral(n, w), (n, w))
    print("n", n, "inicio", a, "paso", b, "un extremo", sum(izquierdas.values()),
          "ambos", sum(ambas.values()))


def comprobar(n):
    filas = [1]
    for i in range(1, n+1):
        filas = [0]+[(filas[w-1]+(filas[w] if w < i else 0)) if 3*w >= 2*i else 0
                     for w in range(1, i+1)]
    activos = 0
    for w, buenas in enumerate(filas):
        exigir(buenas == formula(n, w), (n, w))
        total = comb(n, w)
        comunes = max(0, 2*buenas-total)
        if 32*n <= 39*w+7:
            exigir(8*comunes >= total, (n, w))
            activos += 1
        if n <= 64:
            exigir(comunes <= bilateral(n, w), (n, w))
    w = (165*n+199)//200
    suma = bilateral(n, w)
    exigir(suma >= 2*filas[w]-comb(n, w), (n, w))
    print("longitud", n, "pesos con octavo", activos, "peso de ensayo", w,
          "fracción bilateral en millonésimas", 10**6*suma//comb(n, w))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--enumerar", nargs="+", type=int, required=True)
    parser.add_argument("--tablas", nargs="+", type=int, required=True)
    args = parser.parse_args()
    if min(args.enumerar+args.tablas) < 0:
        parser.error("Se requieren anchos no negativos")
    for n in args.enumerar:
        for a, b in [(0, 1), (17, 27), (2**n, 5)]:
            enumerar(n, a, b)
    for n in args.tablas:
        comprobar(n)


if __name__ == "__main__":
    main()
