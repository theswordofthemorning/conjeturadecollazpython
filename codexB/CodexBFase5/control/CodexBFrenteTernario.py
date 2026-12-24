"""Controles de R531–552 con enteros exactos. Sin acceso de escritura al laboratorio."""
from collections import Counter


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def traza(x, d):
    w = 0
    for _ in range(d):
        w += x % 2
        x = T(x)
    return x, w


def escala(x):
    p = 1
    while p*3 <= x:
        p *= 3
    return p


def giro(x, p):
    return (x + (2+x % 2)*p)//2


def sube(x, p):
    return (3*(x + (3-x % 2)*p)+1)//2


def posicion(k, n, b):
    if not k:
        return (8, 7)[b]
    j, t = divmod(n, 3)
    p = 3**k
    x = posicion(k-1, j, int(t > 0))
    x = sube(x, p)
    for _ in range(b+2*(t == 2)):
        x = giro(x, p*3)
    return x


def coste(k, n, b):
    c = 1+b
    for _ in range(k):
        n, t = divmod(n, 3)
        c += 2**t
    assert n == 0
    return c


def niveles(W):
    print("Piso, puntos, entradas, bloques de 2 y de 4, precios mínimo y máximo")
    anterior = {2}
    for w in range(1, W+1):
        p = 3**w
        rueda = {x for x in range(2*p, 3*p) if x % 3}
        x = min(rueda)
        vistos = set()
        while x not in vistos:
            vistos.add(x)
            x = giro(x, p)
        assert vistos == rueda and x == min(rueda)
        entradas = {sube(u, p//3) for u in anterior}
        assert entradas == {v for v in rueda if v % 9 in (2, 8)}
        mapa = {}
        anchos = Counter()
        for u in anterior:
            y = sube(u, p//3)
            ancho = 4 if u % 3 == 1 else 2
            anchos[ancho] += 1
            assert y in entradas
            for i in range(ancho):
                assert (y in entradas) == (i == 0) and y not in mapa
                mapa[y] = (u, i)
                y = giro(y, p)
            assert y in entradas
        assert mapa.keys() == rueda
        precios = {posicion(w-1, n, b): coste(w-1, n, b)
                   for n in range(3**(w-1)) for b in (0, 1)}
        assert precios.keys() == rueda
        assert len(precios) == 2*3**(w-1)
        assert min(precios.values()) == w and max(precios.values()) == 4*w-2
        print(w, len(rueda), len(entradas), anchos[2], anchos[4],
              min(precios.values()), max(precios.values()))
        if 65 in rueda:
            print("  Posición 65, origen y desfase", mapa[65], "precio de la dirección", precios[65])
        anterior = rueda


def frente(D):
    s = {2}
    print("Fecha, ancho binario, tamaño del frente, puntos nuevos, máximo, fecha de entrada más tardía")
    primera = {}
    for d in range(D+1):
        B = 2**d
        leer = {}
        tarde = 0
        for i in range(B):
            alto, w = traza(2*B+i, d)
            bajo, v = traza(B+i, d)
            assert w == v and 3**w == alto-bajo and 2*3**w <= alto < 3**(w+1)
            assert alto % 3 and leer.setdefault(alto, bajo) == bajo
        assert leer.keys() == s
        for n in range(1, 3*B):
            x = n
            for j in range(d+2):
                if x in s:
                    tarde = max(tarde, j)
                    break
                x = T(x)
            else:
                raise AssertionError((n, d))
        nuevos = len(s)-len(primera)
        assert primera.keys() <= s
        for x in s:
            primera.setdefault(x, d)
        print(d, B, len(s), nuevos, max(s), tarde)
        if not d % 5:
            assert len(s) <= 27**(d//5)+29**(d//5)
        if d < D:
            pares = [(x, escala(x)) for x in s]
            s = {T(x+i*p) for x, p in pares for i in (2, 3)}
    assert primera[65] == 6
    origenes = [x for x in range(128, 192) if traza(x, 6)[0] == 65]
    print("Primera aparición de 65 en fecha", primera[65], "desde", origenes)


if __name__ == "__main__":
    niveles(10)
    frente(18)
