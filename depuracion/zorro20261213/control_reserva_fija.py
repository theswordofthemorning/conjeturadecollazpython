"""Reserva de cifras ternarias y primera entrada de la pendiente bajo el tope."""
import argparse
from collections import Counter
from fractions import Fraction

from control_regreso_total import exigir, paso
from reloj_terminales import F

TOPE = Fraction(33, 16)


def orden(a, base):
    n = 0
    while a % base == 0:
        a //= base
        n += 1
    return n


def pequenos(limite):
    mayores = []
    for a in range(1, limite+1):
        z, v, d = a, 0, 0
        while z > 2:
            v += z % 2
            z = paso(z)
            d += 1
            exigir(d <= 150 and v <= 87, (a, z))
        mayores.append((v, d, a))
    print('pequeños', limite, 'máximo de impares', max(mayores),
          'máximo de pasos', max(d for _, d, _ in mayores))


def proyectar(p, I, delta, A):
    x = 81*p+20
    R = orden(x+1, 2)
    z = A
    w = 0
    for _ in range(max(I-R, 0)):
        w += z % 2
        z = paso(z)
    y = z
    e = 0
    for _ in range(min(I, R)):
        e += int(y % 2 == 0)
        y = paso(y)
    exigir(y+1 == 3**(R+delta)*((x+1) >> R), (p, I, A))
    g = e+delta
    M = ((x+1) >> max(0, R-I))*3**(g+max(0, R-I)) - z
    exigir(1 <= M <= 2**e, (p, e, M))
    if I <= R:
        exigir(A == x and I == R and not g, (p, I, A))
        return 'propio corto'
    q = w-g
    d = I-R
    lam = Fraction(2**d, 1)*Fraction(3)**(-q)
    a = A-81*p*lam
    exigir(a+1 <= 21*lam, (a, lam))
    if q <= 4+orden(p, 3):
        exigir(a.denominator == 1 and a > 0, a)
        b, v = int(a), 0
        for _ in range(d):
            v += b % 2
            b = paso(b)
        exigir(b == 21*3**g-M and b >= 20 and v == w, (p, a, b))
        exigir(q > orden(p, 3), (A, p, q))
        return 'entero sin resto'
    return 'fuera de la reserva'


def lectores(fin, exceso):
    comparaciones = Counter()
    elegidos = 0
    altos = 0
    for p in range(3, fin, 8):
        x = 81*p+20
        R = orden(x+1, 2)
        if F(x) % 4 != 3:
            continue
        elegidos += 1
        for delta in (0, 1):
            z = 3**(R+delta)*((x+1) >> R)-1
            estados = [z]
            for I in range(R+exceso+1):
                altos += len(estados)
                for A in estados:
                    if (A%9 == 2 and A<18*p) or (A%81 == 20 and A<162*p):
                        comparaciones[proyectar(p, I, delta, A)] += 1
                estados = [2*a for a in estados]+[(2*a-1)//3 for a in estados if a%3 == 2]
    print('lectores físicos', fin, exceso, elegidos, altos, sorted(comparaciones.items()))


def primera_entrada(d, a, largo):
    """Partida de prueba a+2^d n. Validar las clases al primer cruce."""
    def visitar(i, v, t, palabra):
        # La inversa acumulada es (t + 2^(d+i) n) / 3^v.
        if 16*2**(d+i) <= 33*3**(93+v):
            k = 3**v
            n = -t*pow(2, -d-i, k) % k
            for b in (n, n+k):
                z = a+(b << d)
                for impar in palabra:
                    if impar:
                        exigir(z%3 == 2, (d, a, z))
                        z = (2*z-1)//3
                    else:
                        z *= 2
                exigir(z*k == t+(b << (d+i)), z)
            exigir((t+((n+1) << (d+i)))%k != 0, (n, k))
            cruce[i, v] += 1
        elif i < largo:
            visitar(i+1, v, 2*t, palabra+[0])
            visitar(i+1, v+1, 2*t-3**v, palabra+[1])

    cruce = Counter()
    visitar(0, 0, a, [])
    return cruce


def agregado(d, largo):
    estados = {0: 1}
    cruce = Counter()
    for i in range(largo+1):
        nuevos = Counter()
        for v, cantidad in estados.items():
            if 16*2**(d+i) <= 33*3**(93+v):
                cruce[i, v] += cantidad
            else:
                nuevos[v] += cantidad
                nuevos[v+1] += cantidad
        estados = nuevos
    masa = sum(Fraction(n*3**v, 4**i) for (i, v), n in cruce.items())
    fraccion = sum(Fraction(n, 3**v) for (i, v), n in cruce.items())
    lam = Fraction(2**d, 3**93)
    exigir(0 <= fraccion <= (TOPE/lam)**2*masa and masa <= 1, masa)
    return cruce, masa, fraccion


def contraste(largo, fondo):
    inicial = Fraction(2**156, 3**93)
    exigir(21*inicial/2 < 4096 and inicial > 384, inicial)
    cota = 42*TOPE**2/inicial
    exigir(cota < Fraction(1, 2), cota)
    print('cota total', cota)
    for d in (156, 157):
        c, _, _ = agregado(d, largo)
        exigir(primera_entrada(d, 4097, largo) == c and c, (d, largo))
        e, m, r = agregado(d, fondo)
        print('primer cruce', d, largo, sum(c.values()), 'horizonte', fondo,
              'tipos', len(e), 'peso por millón', int(m*10**6),
              'cota de clases por mil millones', int(r*10**9))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fin', type=int, required=True)
    parser.add_argument('--exceso', type=int, required=True)
    parser.add_argument('--directo', type=int, required=True)
    parser.add_argument('--fondo', type=int, required=True)
    args = parser.parse_args()
    pequenos(4096)
    lectores(args.fin, args.exceso)
    contraste(args.directo, args.fondo)
