"""Recuento por capas, contraste exhaustivo y segunda recurrencia inversa."""
import argparse
from itertools import product

from control_regreso_total import exigir, paso
from red_finita import cola_binomial


def umbrales(h):
    # Mayor w tal que 3^w < 2^(d+1). Para d+1=h da el q binomial.
    w = 0
    fila = []
    for d in range(h+1):
        if 3**(w+1) < 2**(d+1):
            w += 1
        fila.append(w)
    return fila


def directo(h, t, q, maximos):
    fila = [1]
    for d in range(t+1, h+1):
        siguiente = [0]*(min(d-t, maximos[d])+1)
        for w, numero in enumerate(fila):
            siguiente[w] += numero
            if w+1 < len(siguiente):
                siguiente[w+1] += numero
        fila = siguiente
    return sum(numero*max(0, w+t+1-q) for w, numero in enumerate(fila))


def inverso(h, t, q):
    # Comenzar en las hojas con cargo posible y retroceder un nivel cada vez.
    fila = {w: w+t+1-q for w in range(max(q-t, 0), h-t+1) if 3**w < 2**(h+1)}
    for d in range(h-1, t-1, -1):
        fila = {w: fila.get(w, 0)+fila.get(w+1, 0)
                for w in range(max(0, q-t-(h-d)), d-t+1) if 3**w < 2**(d+1)}
    return fila.get(0, 0)


def exhaustivo(h, t, q):
    suma = 0
    for palabra in product((0, 1), repeat=h-t):
        w = 0
        for j, bit in enumerate(palabra, 1):
            w += bit
            if 3**w >= 2**(t+j+1):
                break
        else:
            suma += max(0, w+t+1-q)
    return suma


def coste_real(h, q):
    total = 0
    for x in range(1, 2**h):
        y, w = x, 0
        for _ in range(h):
            w += y % 2
            y = paso(y)
            if y >= 2**h:
                break
        else:
            total += max(0, w+1-q)
    return total


def verificar(h, hasta):
    maximos = umbrales(h)
    q = maximos[h-1] if h else 0
    exigir(3**q <= 2**h < 3**(q+1), (h, q))
    bosque = 0
    for t in range(h):
        valor = directo(h, t, q, maximos)
        exigir(valor == inverso(h, t, q), (h, t))
        if h <= hasta:
            exigir(valor == exhaustivo(h, t, q), ("palabras", h, t))
        bosque += valor
    if h <= hasta:
        real = coste_real(h, q)
        exigir(real <= bosque, (h, real, bosque))
    binomial = 3*h*h+cola_binomial(h, q)
    prefijos = 3*h*h+h*(h+1)+bosque
    print("h", h, "q", q, "binomial", binomial, "prefijos", prefijos,
          "razón en millonésimas", 10**6*prefijos//binomial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--exhaustivo-hasta", type=int, required=True)
    args = parser.parse_args()
    if min(args.anchos) < 0 or args.exhaustivo_hasta < 0:
        parser.error("Los parámetros deben ser no negativos")
    for h in args.anchos:
        verificar(h, args.exhaustivo_hasta)


if __name__ == "__main__":
    main()
