"""Intercambios en el sufijo y primera caída justo tras una escala diádica."""
import argparse
from bisect import bisect_left

from control_regreso_total import exigir, paso


def piso(h):
    a = 0
    while 3**(a+1) <= 2**h:
        a += 1
    return a


def termino(bits):
    v = d = 0
    for i, b in enumerate(bits):
        if b:
            v = 3*v+(1 << i)
            d += 1
    return v, d


def sufijo(m, codigo):
    inverso = [0]*8
    for i in range(m):
        n = piso(4*i+4)-piso(4*i)
        inverso.extend([1, 0] if codigo >> i & 1 else [0, 1])
        inverso.extend([1, n-2])
    r = 0
    for i, b in enumerate(inverso, 1):
        r += b
        exigir(3**r <= 2**i, (codigo, i))
    return inverso[::-1]


def cobertura(m, h):
    c = 8+4*m
    P = 2**(c+2)
    A = piso(h)+1
    v, d = termino(sufijo(m, 0))
    inverso = pow(3, -A-1, P)
    incrementos = []
    for i in range(m):
        delta = (1 << (c-10-4*i))*3**piso(4*i)
        exigir(termino(sufijo(m, 1 << i)) == (v+delta, d), i)
        incrementos.append(-inverso*delta % P)
    residuos = [-inverso*v % P]
    for b in incrementos:
        residuos += [(x+b) % P for x in residuos]
    tabla = sorted((x, k) for k, x in enumerate(residuos))
    saltos = [y[0]-x[0] for x, y in zip(tabla, tabla[1:])]
    mayor = max(saltos+[P+tabla[0][0]-tabla[-1][0]])
    return tabla, mayor


def medios(l, w, n):
    for i in range(n):
        bits = [1]*w+[0]*(l-w)
        if i:
            # Permutación reproducible. La verificación usa solo enteros.
            semilla = i
            for j in range(l-1, 0, -1):
                semilla = (6364136223846793005*semilla+1442695040888963407) % 2**64
                k = semilla*(j+1) >> 64
                bits[j], bits[k] = bits[k], bits[j]
        minimo = razon = 1
        potencia = 1
        corte = 0
        for j, b in enumerate(bits, 1):
            potencia *= 3**b
            if potencia*razon < minimo*2**j:
                minimo, razon, corte = potencia, 2**j, j
        yield bits[corte:]+bits[:corte]


def comprobar(h, m, n, borde):
    M = 2**(h+1)-1 if borde else 2**h
    c = 8+4*m
    d = piso(4*m)
    A = piso(h)+1
    l = h-c-11
    w = A-d-10
    P = 2**(c+2)
    K = 2**c//12
    exigir(0 < w <= l and 3**w >= 2**l, (h, m))
    a = M//8192+1
    tabla, salto = cobertura(m, h)
    usados = set()
    caidas = [0, 0]
    mayor = 0
    for bits in medios(l, w, n):
        v, r = termino(bits)
        exigir(r == w, (r, w))
        u = ((-v*pow(3, -w, 2**l)-177147*a-14762)*pow(177147, -1, 2**l)) % 2**l
        if u in usados:
            continue
        usados.add(u)
        y = (3**w*(177147*(a+u)+14762)+v) >> l
        punto = y*pow(3, d-A-1, P) % P
        b, codigo = tabla[bisect_left(tabla, (punto, -1)) % len(tabla)]
        j = (b-punto) % P
        exigir(j < salto <= K, (h, m, salto, K, j))
        x = 6144*(a+u+2**l*j)+511
        exigir(3*M+1 < 4*x <= 4*M and x % 12 == 7, (M, x))
        s = sufijo(m, codigo)
        z, r = termino(s)
        exigir(r == d and (3**d*y+3**(A+1)*j+z) % P == 0, j)
        t = maximo = x
        impares = 0
        for i, bit in enumerate([1]*9+[0, 1]+bits+s, 1):
            exigir(t % 2 == bit, (i, t))
            impares += bit
            t = paso(t)
            maximo = max(t, maximo)
            exigir(3**impares >= 2**i and t >= x, (i, x, t))
        exigir(i == h and impares == A and t % 4 == 0 and paso(paso(t)) < x, t)
        exigir(2**h*t <= 3**A*(x+h), (x, t))
        caidas[int(paso(t) >= x)] += 1
        mayor = max(mayor, maximo//M)
    print("h", h, "borde", "superior" if borde else "inferior", "m", m,
          "salto en millonésimas de K", 10**6*salto//K,
          "caídas en h+1 y h+2", *caidas, "pico mayor en bits de ⌊pico/M⌋", mayor.bit_length())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    parser.add_argument("--bloques", type=int, required=True)
    parser.add_argument("--muestras", type=int, required=True)
    args = parser.parse_args()
    if min(args.anchos) < 4*args.bloques+32 or min(args.bloques, args.muestras) < 1:
        parser.error("Bloques y muestras positivos, anchuras ≥ 4·bloques+32")
    for h in args.anchos:
        for extremo in (False, True):
            comprobar(h, args.bloques, args.muestras, extremo)


if __name__ == "__main__":
    main()
