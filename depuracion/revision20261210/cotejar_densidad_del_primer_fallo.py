"""Resuelve las congruencias de todas las palabras legales hasta el primer fallo."""
import argparse
from fractions import Fraction
from math import gcd

from cotejar_reloj_del_primer_trit_libre import fechas, potencia


def cilindro(numerador, salto, divisor):
    comun = gcd(salto, divisor)
    if numerador % comun:
        return None
    modulo = divisor//comun
    if modulo == 1:
        return 0, 1
    return (-(numerador//comun)*pow(salto//comun, -1, modulo) % modulo, modulo)


def masa(cilindros):
    elegidos = []
    for resto, modulo in sorted(cilindros, key=lambda par: par[1]):
        if all(resto % previo != a for a, previo in elegidos):
            elegidos.append((resto, modulo))
    return sum((Fraction(1, modulo) for _, modulo in elegidos), Fraction())


def palabras(r, q, M, H, D):
    ternario = potencia(M)
    binario = 1 << (H+3)
    P = binario*ternario
    x = binario*((r+q)*pow(q*binario, -1, ternario) % ternario+ternario)-1
    primeros = {K: D+1 for K in (1, 2, 64)}
    clases = {K: set() for K in primeros}
    y, incremento = x, P
    for j in range(H+1):
        # En x+P*l, cada origen posible es (N+salto*l)/den.
        nivel = [(y, 1)]
        salto = incremento
        for h in range(D+1):
            nuevos = []
            for N, den in nivel:
                libre = cilindro(N, salto, den)
                if libre is None:
                    continue
                for K in primeros:
                    if h > primeros[K] or salto > K*P*den:
                        continue
                    margen = N-K*x*den
                    if K == 2:
                        conocido = ((salto == P*den and N == x*den)
                                    or (3*salto == 4*P*den and 3*N == (4*x-1)*den)
                                    or (2*salto == 3*P*den and 2*N == (3*x+1)*den)
                                    or (salto == 2*P*den and N == 2*x*den))
                        if conocido or (salto == K*P*den and margen > 0):
                            continue
                    elif salto == K*P*den and margen >= (35*den if K == 64 else 0):
                        continue
                    res = libre
                    if K == 64:
                        if (N-3*den) % 8:
                            continue
                        res = cilindro(N, salto, 3*den)
                        if res is None:
                            continue
                    if h < primeros[K]:
                        primeros[K] = h
                        clases[K].clear()
                    clases[K].add(res)
                if h < D:
                    nuevos.extend(((2*N, den), (2*N-den, 3*den)))
            nivel = nuevos
            salto *= 2
        y = (3*y+1)//2
        incremento = 3*incremento//2
    return {K: (h, masa(clases[K])) for K, h in primeros.items()}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--trits', nargs='+', type=int, required=True)
    ap.add_argument('--horizonte', type=int, required=True)
    ap.add_argument('--referencia', choices=['737902/6385', '784445/11513'], required=True)
    args = ap.parse_args()
    if min(args.trits) < 2 or args.horizonte < 2:
        ap.error('Se requieren al menos dos trits y dos pasos de destino.')
    r, q = map(int, args.referencia.split('/'))
    for M in args.trits:
        limites = fechas(r, q, M, args.horizonte)
        directo = palabras(r, q, M, args.horizonte, max(v.h for v in limites.values()))
        fila = []
        for K in (64, 2, 1):
            h, peso = directo[K]
            assert h == limites[K].h and 0 < peso <= 1
            fila.append(f'{h} con masa {peso}')
        print(f'M={M}: '+', '.join(fila)+'.', flush=True)
