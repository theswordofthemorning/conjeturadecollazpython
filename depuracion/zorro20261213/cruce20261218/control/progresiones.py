"""Cotejo entero de la referencia, de los enlaces y de dos tipos de muestreo."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import comb


def exigir(condicion, dato):
    if not condicion:
        raise ValueError(dato)


def T(x):
    if x % 2:
        x = 3*x+1
    return x//2


@lru_cache(65536)
def avanza(k, x):
    w = 0
    for _ in range(k):
        w += x % 2
        x = T(x)
    return w, x


def leer(p, v, k):
    h, b = p
    w, z = avanza(k, 3**h*v+b)
    return h+w, z


def marcos(n, salto):
    """Se recorre el marco entero pequeño, incluso b=0 y b=2^n."""
    revisados = 0
    extremos = set()
    for j in range(n+1):
        for a, b in product(range(n+1-j), range(2**n+1)):
            h, z = avanza(j, b)
            p = (h+a, z)
            extremos.add(p)
            for w in range(1, 2**n+1, 2):
                for i in (0, 1, 2**salto-1, 2**salto, 2**salto+1):
                    x = b+2**j*3**a*w*i
                    exigir(avanza(j+salto, x)[1] == leer(p, w*i, salto)[1], (a, b, j, w, i))
                    revisados += 1
    print("Orígenes con prefijo y prolongación, partículas distintas", revisados, len(extremos))


def dispersion(n, salto):
    casos = enlaces = 0
    for h in range(n+1):
        f = 2*h
        for w in range(1, 2**n+1, 2):
            largo = 2**f*w
            suma = 0
            histograma = [0]*(f+1)
            for r in range(largo):
                q = avanza(f, r)
                histograma[q[0]] += 1
                suma += (q[0]-h)**2
                for i in (0, 1, 2**salto+3):
                    u = largo*i+r
                    caso = leer(q, w*i, salto)
                    exigir(avanza(f+salto, u) == caso, (n, h, w, r, i))
                    casos += 1
            exigir(histograma == [w*comb(f, j) for j in range(f+1)], (h, w))
            exigir(4*suma == f*largo, (h, w, suma))
            exigir(len({(w*i) % 2**salto for i in range(2**salto)}) == 2**salto, w)
            enlaces += 1
    print("Elevaciones de referencia, identidades de dispersión", casos, enlaces)


def nexos(n, salto):
    # Sólo se cotejan los enlaces y alturas con un corte corto. La cota de
    # probabilidad de Lean usa un reloj de 256*n + m^2, mucho más largo.
    total = hechos = 0
    d = salto+4*n
    for j, a in ((0, 0), (n, 0), (0, n), (n//2, n-n//2)):
        for b in (0, 1, 2**n):
            h, z = avanza(j, b)
            p = (h+a, z)
            w = 2**n-1
            f = 2*p[0]
            W = 2**f*w
            for r in {0, W//2, W-1}:
                q = avanza(f, r)
                for v in range(2**salto):
                    i = 2**d+v
                    x = b+2**j*3**a*w*i
                    u = W*i+r
                    exigir(2**d <= min(x, u) and max(x, u) <= 2**d*min(x, u), (x, u))
                    total += 1
                    if leer(p, w*v, salto) == leer(q, w*v, salto):
                        exigir(avanza(j+salto, x)[1] == avanza(f+salto, u)[1], (x, u))
                        hechos += 1
    print("Comparaciones de borde, coincidencias levantadas", total, hechos)


def muestras(objetivo, cantidad, anchos, limite):
    def pasa(x):
        if not x:
            return False
        for _ in range(limite+1):
            if x == objetivo:
                return True
            if x == 1:
                return False
            x = T(x)
        raise ValueError("Reloj insuficiente")
    print("objetivo,N,M,libre_min,fija_min,total,fija_max,libre_max")
    for ancho in anchos:
        filas = [[int(pasa(ancho*i+b)) for b in range(ancho)] for i in range(cantidad)]
        fijas = [sum(col) for col in zip(*filas)]
        minimo = sum(map(min, filas))
        maximo = sum(map(max, filas))
        total = sum(fijas)
        exigir(minimo <= min(fijas) <= max(fijas) <= maximo, ancho)
        exigir(total == sum(pasa(i) for i in range(cantidad*ancho)), ancho)
        print(objetivo, cantidad, ancho, minimo, min(fijas), total, max(fijas), maximo, sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--salto", type=int, required=True)
    p.add_argument("--objetivo", type=int, required=True)
    p.add_argument("--cantidad", type=int, required=True)
    p.add_argument("--anchos", type=int, nargs="+", required=True)
    p.add_argument("--limite", type=int, required=True)
    op = p.parse_args()
    if min(op.bits, op.salto, op.cantidad, op.limite, *op.anchos) <= 0 or op.objetivo <= 8:
        p.error("Usar cotas positivas y objetivo mayor que 8")
    marcos(op.bits, op.salto)
    dispersion(op.bits, op.salto)
    nexos(op.bits, op.salto)
    muestras(op.objetivo, op.cantidad, op.anchos, op.limite)
