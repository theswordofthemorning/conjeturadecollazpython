"""Cotas racionales y dos controles de los récords de precio en Alturas."""
from argparse import ArgumentParser
from fractions import Fraction as F


def logaritmo(q, n):
    x = F(q - 1, q + 1)
    t = x
    suma = 0
    for i in range(n):
        suma += 2 * t / (2 * i + 1)
        t *= x * x
    return suma, suma + 2 * t / ((2 * n + 1) * (1 - x * x))


def corto(x, cifras, superior=False):
    escala = 10**cifras
    u = x * escala
    p = -(-u.numerator // u.denominator) if superior else u.numerator // u.denominator
    return "%d.%0*d" % (p // escala, cifras, p % escala)


def intervalo(nombre, inferior, superior, cifras):
    assert inferior <= superior and superior - inferior < F(1, 10**cifras)
    print(nombre, corto(inferior, cifras), corto(superior, cifras, True))


def frontera(pasos):
    limite = [0]
    w = 0
    for j in range(1, pasos + 1):
        if 3**(w + 1) < 1 << j:
            w += 1
        assert 3**w < 1 << j < 3**(w + 1)
        limite.append(w)
    return limite


def inferiores(h, piso):
    # Cantidad de palabras de cada peso aún en G≤1. Si la barrera
    # no ganó un entero, una sola celda aporta el primer cruce.
    u = [1]
    v = [1]
    filas = [1]
    cruzan = []
    for j in range(1, h + 1):
        filas = [filas[0]] + [a + b for a, b in zip(filas, filas[1:])] + [filas[-1]]
        salidas = filas.pop() if piso[j] == piso[j - 1] else 0
        r = piso[j] + 1
        assert len(filas) == r
        u.append(2 * u[-1] - salidas)
        v.append(4 * v[-1] - salidas * 3**r)
        if salidas:
            cruzan.append((j, r, salidas))
    assert u[-1] == sum(filas)
    assert v[-1] == sum(c * 3**w for w, c in enumerate(filas))
    return u, v, cruzan


def superiores(h, p, pasos=0, peso=0):
    # Dinámica de probabilidades sin división. Índice = número de pares.
    por_pares = [1]
    totales = [1]
    pot = 3**peso
    for j in range(1, h + 1):
        pot *= 3
        primero = [p * por_pares[0]]
        centro = [a + p * b for a, b in zip(por_pares, por_pares[1:])]
        por_pares = primero + centro + [por_pares[-1]]
        if pot // (3**(len(por_pares)-1)) <= 1 << (pasos + j):
            por_pares.pop()
        totales.append(sum(por_pares))
    return totales


def contraste(h, p, debajo):
    encima = superiores(h, p)
    # Descomposición por el instante único de máximo de la trayectoria.
    for j in range(h + 1):
        assert sum(encima[i] * debajo[j - i] for i in range(j + 1)) == (p + 1)**j


def calcular(h, cifras):
    # b=(1+sqrt(3))/(2 sqrt(2)) < 483/500.
    b = F(483, 500)
    assert 2 * b**2 > 1 and (2 * b**2 - 1)**2 > F(3, 4)
    d2, u2 = logaritmo(2, 100)
    d3, u3 = logaritmo(3, 100)
    u, v, cruces = inferiores(h, frontera(h))
    contraste(h, 1, u)
    contraste(h, 3, v)
    print("Plazo", h, "fechas positivas de primer cruce", len(cruces))
    print("Descomposiciones del máximo verificadas", 2 * (h + 1))
    denom = 4**h
    peso = sum(c * 3**r * r * 4**(h-j) for j, r, c in cruces)
    reloj = sum(c * 3**r * j * 4**(h-j) for j, r, c in cruces)
    falta = F(v[h], denom)
    assert falta <= b**h
    a = (peso * d3 - reloj * u2) / denom
    z = (peso * u3 - reloj * d2) / denom + falta * (u3 - d2)
    tiempo = F(sum(x * 4**(h-j) for j, x in enumerate(v[:-1])), denom)
    # Identidad de Wald para el reloj truncado. La esperanza del valor
    # al parar incluye la parte negativa de los que siguen vivos.
    assert tiempo == F(reloj + h * v[h], denom)
    mu_min, mu_max = 3 * d3 / 4 - u2, 3 * u3 / 4 - d2
    bajo = mu_min * tiempo
    alto = mu_max * (tiempo + b**h / (1-b))
    assert max(bajo, a) <= min(alto, z)
    assert sum(c * 2**(h-j) for j, r, c in cruces) == 2**h - u[h]
    # E* exp(-Z) hasta h es la probabilidad justa de cruzar hasta h.
    justo = F(u[h], 2**h)
    intervalo("Media de Z", a, z, cifras)
    intervalo("Nunca superar uno con bits justos", justo - falta, justo, cifras)
    intervalo("Factor comun c*", (justo - falta) / z, justo / a, cifras)
    for w in range(11, 17):
        d = F(superiores(h, 3, 16, w)[-1], denom)
        cola = b**(h+1) / (1-b)
        intervalo("d con peso %d" % w, d - cola, d, cifras)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--plazo", type=int, required=True)
    parser.add_argument("--cifras", type=int, required=True)
    op = parser.parse_args()
    if op.plazo < 1 or op.cifras < 1:
        parser.error("Se requieren enteros positivos")
    calcular(op.plazo, op.cifras)
