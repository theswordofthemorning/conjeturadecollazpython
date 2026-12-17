"""Picos de potencia antes de la primera caída en h+1 o h+2."""
import argparse
from math import comb, log2, sqrt

from control_caida_diadica import cobertura, piso
from control_regreso_total import exigir, paso


def umbral(M, a, b):
    """Menor Y entero con Y^b > M^(a+b)."""
    objetivo = M**(a+b)
    izq, der = M, 1 << (objetivo.bit_length()//b+1)
    while izq+1 < der:
        centro = (izq+der)//2
        if centro**b <= objetivo:
            izq = centro
        else:
            der = centro
    exigir(izq**b <= objetivo < der**b, M)
    return der


def cota(M, Y, h):
    pesos = [w for w in range(h+1) if 2**h < 2*3**w < 8*2**h]
    filas = []
    for i in range(h+1):
        n = 0
        for w in pesos:
            for r in range(max(0, w+i-h), min(i, w)+1):
                if 2**i*Y < 3**r*2*M:
                    n += comb(i, r)*comb(h-i, w-r)
        filas.append(2*n)
    return filas


def censo(M, a, b):
    h = M.bit_length()-1
    Y = umbral(M, a, b)
    filas = cota(M, Y, h)
    cargos = [0]*(h+1)
    altos = grandes = pico = 0
    for x in range(2**(h+1)):
        y, w, maximo, fecha = x, 0, x, 0
        pesos = [0]
        for i in range(1, h+3):
            w += y % 2
            y = paso(y)
            if i <= h:
                pesos.append(w)
                maximo = max(maximo, y)
            if y < x and not fecha:
                fecha = i
        if 2**h < 2*3**pesos[h] < 8*2**h:
            for i, r in enumerate(pesos):
                cargos[i] += (2**i*Y < 3**r*2*M)
        if x <= M and fecha in (h+1, h+2):
            pico = max(pico, maximo)
            if maximo >= Y:
                altos += 1
                grandes += x > 2*h
    exigir(filas == cargos and grandes <= sum(filas) and altos <= sum(filas)+2*h, M)
    print("M", M, "Y", Y, "altos", altos, "entre x>2h", grandes,
          "cota sin 2h", sum(filas), "máximo sin umbral", pico)


def bloque(n, w, sube):
    """Prefijos y sufijos del mismo signo respecto de la recta pi."""
    if not 0 <= w <= n:
        return 0
    fila = [1]+[0]*w
    potencias = [3**r for r in range(w+1)]
    for i in range(1, n+1):
        for r in range(min(i, w), -1, -1):
            inicio = (potencias[r] > 2**i) == sube
            final = i == n or (potencias[w-r] > 2**(n-i)) == sube
            fila[r] = fila[r]+(fila[r-1] if r else 0) if inicio and final else 0
    return fila[w]


def entropia(q):
    return -q*log2(q)-(1-q)*log2(1-q)


def exponente(a, b):
    p = 1/log2(3)
    z = p*a/b
    izq, der = z/(1-p), 1-z/p
    if izq >= der:
        raise ValueError("Se requiere 0 < a/b < 1−log₃ 2")

    def coste(q):
        return -p*log2(q)-(1-p)*log2(1-q)

    for _ in range(46):
        t = (izq+der)/2
        u, v = p+z/t, p-z/(1-t)
        if coste(u) > coste(v):
            izq = t
        else:
            der = t
    return t, t*entropia(u)+(1-t)*entropia(v)


def dos_tramos(h, a, b, m, t):
    M = 2**h
    Y = umbral(M, a, b)
    superior = sum(cota(M, Y, h))+2*h
    l = h-19-4*m
    w = piso(h)+1-piso(4*m)-10
    exigir(0 < w <= l and 3**w >= 2**l, (h, m))
    _, salto = cobertura(m, h)
    exigir(salto <= 2**(8+4*m)//12, (h, m, salto))
    # El valor de t solo selecciona algunos cortes para la cota inferior.
    inferior = 0
    radio = int(sqrt(l))
    for i in range(max(1, int(t*l)-radio), min(l, int(t*l)+radio+1)):
        r = 0
        while 3**r*12*M < 2**i*Y:
            r += 1
        if r <= i and r <= w and 3**(w-r) < 2**(l-i):
            inferior += bloque(i, r, True)*bloque(l-i, w-r, False)
    exigir(0 < inferior <= superior, (h, m, inferior, superior))
    print("h", h, "inferior", inferior, "superior", superior)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    parser.add_argument("--bloques", type=int, required=True)
    parser.add_argument("--fraccion", nargs=2, type=int, required=True)
    args = parser.parse_args()
    if min(args.techos+args.anchos+args.fraccion+[args.bloques]) < 1:
        parser.error("Todos los parámetros deben ser positivos")
    a, b = args.fraccion
    t, F = exponente(a, b)
    print("λ", a, "/", b, "aproximaciones de t y F", f"{t:.10f}", f"{F:.10f}")
    for M in args.techos:
        censo(M, a, b)
    for h in args.anchos:
        dos_tramos(h, a, b, args.bloques, t)


if __name__ == "__main__":
    main()
