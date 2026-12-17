"""Factor de primeras marcas por dos recurrencias y comprobación directa."""
import argparse
from fractions import Fraction
from itertools import product

from control_regreso_total import exigir


def paso(z, b):
    return (14*(3**b*z+b)) % 27


def estacionaria():
    fila = [1]
    total = 1
    for potencia in (3, 9, 27):
        periodo = 2*potencia//3
        otra = [0]*potencia
        for z, masa in enumerate(fila):
            for e in range(1, periodo+1):
                v = (3*z+1)*pow(2, -e, potencia) % potencia
                otra[v] += masa*3*4**(periodo-e)
        fila = otra
        total *= 4**periodo-1
        exigir(sum(fila) == total, potencia)
    regreso = [0]*27
    for z, masa in enumerate(fila):
        regreso[paso(z, 0)] += masa
        regreso[paso(z, 1)] += 3*masa
    exigir(regreso == [4*n for n in fila], total)
    return fila, total


def directo(n, pi, masa):
    """Media del máximo marcado y diferencia positiva en el origen."""
    maximo = incremento = 0
    for bits in product((0, 1), repeat=n):
        w = sum(bits)
        for z, veces in enumerate(pi):
            if not veces:
                continue
            y = z
            impares = w
            mejor = 0
            for i in range(n, 0, -1):
                if y == 20:
                    mejor = max(mejor, 2**i*3**(w-impares))
                y = paso(y, bits[i-1])
                impares -= bits[i-1]
            nuevo = max(mejor, 3**w if y == 20 else 0)
            maximo += veces*nuevo
            incremento += veces*(nuevo-mejor)
    return Fraction(maximo, masa*4**n), Fraction(incremento, masa*4**n)


def serie(n, pi, masa):
    """Probabilidades truncadas. Pesa el futuro por 1 y 3, el pasado por 1 y 1."""
    a = [[int(z == 20)] for z in range(27)]
    b = [[int(z == 20)] for z in range(27)]
    yield Fraction(pi[20], masa), Fraction(1)
    destinos = [(paso(z, 0), paso(z, 1)) for z in range(27)]
    q = 0
    for j in range(1, n+1):
        if 3**(q+1) < 2**j:
            q += 1
        exigir(3**q < 2**j < 3**(q+1), j)
        aa = [[0]*(j+1) for _ in range(27)]
        bb = [[0]*(j+1) for _ in range(27)]
        for z, (e, o) in enumerate(destinos):
            f, g, h = a[e], a[o], b[z]
            x, y, v = aa[z], bb[e], bb[o]
            for w in range(j):
                x[w] += f[w]
                x[w+1] += 3*g[w]
                y[w] += h[w]
                v[w+1] += h[w]
        aa[20][:q+1] = [0]*(q+1)
        bb[20][q+1:] = [0]*(j-q)
        a, b = aa, bb
        A = sum(m*sum(f) for m, f in zip(pi, a))
        B = sum(sum(f) for f in b)
        yield Fraction(A, masa*4**j), Fraction(B, 2**j)


def estimar(n, hasta, cifras):
    pi, masa = estacionaria()
    print("Probabilidad estacionaria de 20", Fraction(pi[20], masa))
    u = Fraction(483, 500)
    exigir(2*u*u-1 > 0 and (2*u*u-1)**2 > Fraction(3, 4), u)
    lista = []
    anterior = 0
    for j, (A, B) in enumerate(serie(n, pi, masa)):
        if j:
            exigir(A <= lista[-1][0] and B <= lista[-1][1], j)
        lista.append((A, B))
        if j <= hasta:
            S, inc = directo(j, pi, masa)
            otro = sum(lista[i][1]*lista[j-i][0] for i in range(j+1))
            exigir(S == otro and S == anterior+inc, (j, S, otro, inc))
            anterior = S
    error = u**(n+1)/(1-u)
    izq = Fraction(8, 9)*max(0, A-error)*max(0, B-error)
    der = Fraction(8, 9)*A*B
    escala = 10**cifras
    print("Comprobación directa hasta", hasta, "profundidad de las dos recurrencias", n)
    print("Factor de c multiplicado por", escala, "entre",
          int(izq*escala), "y", -(-der.numerator*escala//der.denominator))
    exigir(0 <= izq <= der < 1, n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profundidad", type=int, required=True)
    parser.add_argument("--directo-hasta", type=int, required=True)
    parser.add_argument("--cifras", type=int, required=True)
    args = parser.parse_args()
    if not 0 <= args.directo_hasta <= args.profundidad or args.cifras < 1:
        parser.error("Usar 0 ≤ directo-hasta ≤ profundidad y cifras positivas")
    estimar(args.profundidad, args.directo_hasta, args.cifras)


if __name__ == "__main__":
    main()
