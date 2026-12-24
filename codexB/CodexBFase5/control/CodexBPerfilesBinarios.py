"""R505–530. Pruebas aritméticas finitas del mecanismo de los prefijos.
Las uniones del ejemplo de periodos son condicionales. No se usan
tablas de llegada a 1 para dar por buena ninguna de ellas.
"""
from collections import Counter


def avanza(x, n):
    w = 0
    for _ in range(n):
        if x % 2:
            x = (3*x+1)//2
            w += 1
        else:
            x //= 2
    return x, w


def escala(m):
    vistos = {}
    for j in range(2*m+1):
        x = 3**j
        h = x.bit_length()-1
        f = m*x//(2**h)
        assert m <= f < 2*m
        if f in vistos:
            i, k = vistos[f]
            a, b = sorted([3**(j-i), 2**(h-k)])
            assert m*(b-a) < a < b
            return j-i, h-k
        vistos[f] = j, h
    raise ArithmeticError


def inversa(y):
    assert y % 3
    soluciones = []
    for k in range(6):
        i, r = divmod(64*y-2**k, 3)
        if not r and i % 3 == 1:
            assert avanza(i, 6) == (y, 1)
            soluciones.append(i)
    assert len(soluciones) == 1
    return soluciones[0]


def sufijos():
    n = 0
    for d in range(1, 15):
        for i in range(1, 2**d):
            y, w = avanza(i, d)
            assert 0 < y < 3**w and y % 3
            for p in (0, 1, 7, 10**35+3):
                assert avanza(2**d*p+i, d) == (3**w*p+y, w)
            n += 1
    t = 0
    for w in range(1, 9):
        for y in range(1, 3**w):
            if y % 3:
                i = y
                for _ in range(w):
                    i = inversa(i)
                assert 0 < i < 2**(6*w) and avanza(i, 6*w) == (y, w)
                t += 1
    print("Binarios no nulos hasta 14 bits", n, "con cuatro prefijos por sufijo")
    print("Ternarios acabados en 1 o 2 hasta 8 tritos", t)


def solapa(p, q):
    a, b, A, B = 8, 9, 256, 243
    salto = (b-a)*(q-p)
    r = b*p+1
    U = r+2*salto+1
    lo, hi = A*r, A*U
    assert A*b*p <= lo and hi <= B*a*(p+1)
    assert hi-lo >= (A+B)*salto
    # Sólo se agregan las igualdades transmitidas por las cuatro escalas.
    padres = {}

    def representante(x):
        padres.setdefault(x, x)
        while x != padres[x]:
            padres[x] = padres[padres[x]]
            x = padres[x]
        return x

    for c in (A*a, A*b, B*a, B*b):
        for i in range(c):
            u, v = representante(c*p+i), representante(c*q+i)
            padres[u] = v
    for i in range(lo, hi-salto):
        assert representante(i) == representante(i+salto)
    grupos = Counter(representante(i) for i in range(lo, hi))
    assert len(grupos) == salto
    print("Prefijos", p, q, "intervalo", lo, hi, "periodos", A*salto, B*salto,
          "mcd", salto, "tamaños", sorted(grupos.values()))


def cuadro(a, m, p, K):
    origenes = [(k, a+m*(j*2**k+i)) for k in range(K+1)
                for j in (p, p+1) for i in range(2**k)]
    for d in range(K, 500):
        resultados = {avanza(n, d-(K-k)) for k, n in origenes}
        if len(resultados) == 1:
            y, w = resultados.pop()
            print("Inicio y paso", a, m, "prefijos", p, p+1, "altura", K, "puntos", len(origenes),
                  "fecha última capa", d, "vértice", y, "peso", w)
            for k in range(K+1):
                capa = [x for h, x in origenes if h == k]
                print("  ", k, len(capa), "desde", min(capa), "hasta", max(capa), "pasos", d-K+k)
            return
    raise ArithmeticError


if __name__ == "__main__":
    for m in range(1, 2001):
        escala(m)
    print("Escalas próximas por casillas con m de 1 a 2000")
    sufijos()
    print("Grafo condicional, escalas 8, 9 multiplicadas por 256, 243. Extremo derecho excluido.")
    for p, q in [(1, 2), (1, 3), (2, 3)]:
        solapa(p, q)
    print("Copias finitas comprobadas directamente con T")
    cuadro(0, 1, 420, 2)
    cuadro(8, 18, 408057, 3)
