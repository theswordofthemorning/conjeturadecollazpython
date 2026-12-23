"""Exact arithmetic supporting the bounds on the gain tail constant."""
import csv
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path

BASE = Path(__file__).resolve().parent
B = Q(3, 2)


def exigir(prueba, datos):
    if not prueba:
        raise ArithmeticError(datos)


def leer():
    leyes = defaultdict(Counter)
    with (BASE / "histograms.csv").open(encoding="ascii", newline="") as datos:
        for fila in csv.DictReader(datos):
            h, n, r, j, c = (int(fila[k]) for k in ("depth", "horizon", "ones", "length", "cells"))
            exigir(0 <= r <= j <= n and 0 <= n <= h and c > 0, fila)
            g = Q(3**r, 2**j)
            exigir(g >= 1, fila)
            leyes[h, n][g] += Q(c, 3**h)
    for clave, ley in leyes.items():
        exigir(sum(ley.values()) == 1, clave)
    return leyes


def directa(leyes):
    # For every ternary residue store 2^h G_h. This uses the two branches,
    # without the suffix filter or any digit-reversed intervals.
    valores = [1]
    for h in range(1, 13):
        nuevos = []
        m = len(valores)
        for y in range(3 * m):
            g = max(2**h, valores[2*y % m])
            if y % 3 == 2:
                g = max(g, 3 * valores[((2*y-1)//3) % m])
            nuevos.append(g)
        if (h, h) in leyes:
            for n, datos in ((h-1, valores), (h, nuevos)):
                ley = {Q(u, 2**n): Q(c, len(datos)) for u, c in Counter(datos).items()}
                exigir(ley == leyes[h, n], (h, n))
        valores = nuevos
    print("Direct branch recurrence checked at depths 1, 10 and 12")


def energia(ley):
    return sum(g*g*p for g, p in ley.items())


def logaritmo(u, n):
    # ln(u) = 2 atanh(z), with a geometric bound on the remaining terms.
    exigir(u >= 1, u)
    z = (u - 1) / (u + 1)
    a = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(n))
    b = a + 2*z**(2*n+1) / ((2*n+1)*(1-z*z))
    return a, b


def superior(leyes):
    for h in (1, 10, 12, 16, 30):
        delta = energia(leyes[h, h]) - energia(leyes[h, h-1])
        print("Delta", h, delta)
        if h == 10:
            exigir(delta == Q(11489579, 63700992), delta)
    exigir(delta == Q(189431015052504933763382443, 1339996239280201224570273792), delta)
    dos_mu = logaritmo(Q(27, 16), 12)[0] / 2
    exigir(dos_mu == Q(295553729166063416637485529085999605686971696,
                       1129688591113501604562859103619834742021264785), dos_mu)
    exigir(delta / dos_mu < Q(5403433441, 10**10), "upper bound")
    print("Upper bound 0.5403433441")


def coeficientes():
    # P_k(s) in ascending powers of s.
    def fila(k):
        return (Q(1), Q(1-4*k, 5), -Q(4*(4*k*k-2*k), 15))

    def p(k, s):
        return sum(a*s**i for i, a in enumerate(fila(k)))

    f = [Q(0) for _ in range(5)]
    for d in range(3):
        bajo = Q(1, 2**d)
        alto = B / 2**d
        extremos = min(p(d, bajo), p(d, alto)), max(p(d+1, bajo), p(d+1, alto))
        exigir(extremos[0] > 0 > extremos[1], extremos)
        print("P margins", d, *extremos)
        for k in range(d+1):
            for i, a in enumerate(fila(k), 2):
                f[i] += a / 2**(d*i)
    # Tail bound sum over d >= 3 of (5s/8)(1+3s/5)^2, with s=x/2^d.
    for i, a in enumerate((Q(5, 8), Q(3, 4), Q(9, 40)), 1):
        f[i] += a * Q(1, 2**(3*i)) / (1-Q(1, 2**i))
    exigir(f == [0, Q(5, 32), Q(109, 64), Q(2193, 17920), -Q(23, 480)], f)
    exigir(f[1]+2*f[2] > 3 and 3*f[3]+4*f[4]*B > 0, "derivative lower")
    exigir(f[1]+2*f[2]*B+3*f[3]*B**2 < 7, "derivative upper")
    return f


def sumar(productos, factor, coef):
    if factor < B:
        productos[factor] += coef
        if not productos[factor]:
            del productos[factor]


def aplica(productos, pesos):
    salida = Counter()
    for g, a in productos.items():
        for v, p in pesos.items():
            sumar(salida, g*v, a*p)
    return salida


def invertir(pesos):
    p = pesos[1]
    interior = {g: q for g, q in pesos.items() if 1 < g < B}
    exigir(min(interior)**7 > B, "nilpotence")
    exigir(7*B*sum(interior.values()) < 3*p, "Lipschitz bound")
    termino = Counter({Q(1): 1/p})
    serie = Counter()
    for _ in range(7):
        serie.update(termino)
        termino = aplica(termino, {v: -q/p for v, q in interior.items()})
    exigir(not termino, "nonzero remainder")
    serie = {v: q for v, q in serie.items() if q}
    exigir(len(serie) == 16, len(serie))
    exigir(aplica(serie, pesos) == {Q(1): Q(1)}, "inverse identity")
    return serie


def integrar(f, serie):
    L = sum(a * B**i for i, a in enumerate(f))
    exigir(L == Q(121479, 28672), L)
    lo = hi = Q(0)
    for g, c in sorted(serie.items()):
        u = B/g
        dato = c*L*(1-u**(-2))
        lo += dato
        hi += dato
        for i in range(1, 5):
            a = -2*c*f[i]*g**i
            if i == 2:
                l, r = logaritmo(u, 10)
            else:
                l = r = (u**(i-2)-1)/(i-2)
            lo += min(a*l, a*r)
            hi += max(a*l, a*r)
    redondeo = Q(13991929350, 10**10)
    exigir(redondeo < lo <= hi < redondeo+Q(1, 10**10) < L, (lo, hi))
    exigir(1/(L-redondeo) > Q(3524032414, 10**10), "lower bound")
    print("16 terms, 1.3991929350 < J < 1.3991929351")
    print("Lower bound 0.3524032414")


def principal():
    leyes = leer()
    directa(leyes)
    superior(leyes)
    pesos = Counter()
    for g, prob in leyes[16, 16].items():
        pesos[min(g, B)] += prob
    masas = [q*59049 for g, q in sorted(pesos.items())]
    exigir(masas == [31614, 120, 3477, 106, 760, 215, 22757], masas)
    for g, q in sorted(pesos.items()):
        print("W", g, "mass x 59049", q*59049)
    integrar(coeficientes(), invertir(pesos))


if __name__ == "__main__":
    principal()
