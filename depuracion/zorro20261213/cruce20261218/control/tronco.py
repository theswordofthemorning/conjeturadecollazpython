"""Cotas enteras del árbol. Contraste de trayectos con las tres dinámicas."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from mmap import mmap, ACCESS_READ


def impar(n):
    assert n > 0
    return n // (n & -n)


def t(n):
    return n//2 if not n%2 else (3*n+1)//2


def c(n):
    return n//2 if not n%2 else 3*n+1


def s(n):
    assert n%2
    return impar(3*n+1)


def iterar(f, n, k):
    for _ in range(k):
        n = f(n)
    return n


def reloj(x, y, r, e):
    assert iterar(t, y, e) == x
    assert iterar(c, y, e+r) == x
    assert iterar(s, impar(y), r) == impar(x)


def constantes():
    assert 76917044**1250 * 4**1127 <= (1 << (28*1250))
    for b, f in [(207107160, 4), (386904479, 2)]:
        assert b**1250 * f**1127 <= (1 << (28*1250))*3**1127
    d, k, h, l = 420000, 17050, 18950, 19000
    assert (k+27)*1250 <= h*1127
    assert ((d+1)*4 << h) <= (1 << l) < 3**11991
    # La cota ln 2 < 0,694 se comprueba por una suma parcial de exp.
    a, suma = Fraction(1), Fraction(1)
    for i in range(1, 9):
        a *= Fraction(694, 1000*i)
        suma += a
    assert suma > 2
    assert (10000+285*d) < (1 << 10)*(285*d-6940*k)
    assert (d+1)*(2*d+l+1) < 1 << 40
    assert k-10-40 == 17000
    # Las últimas dos filas de la prueba de déficit.
    ancho, p, q, m = 214, 285, 124, 88
    n = 2400+8434+13*(m+1)
    assert n == 11991 and 317*(n-1) <= 200*(ancho*m+238)
    num = (ancho-91)*q
    den = ancho*(p+q)
    ganancia = (den*(50*111279984-65536)-num*50*155*65536)//(50*(den-num))
    assert ganancia == 132618176
    assert 3**200 < 1 << 317
    assert Fraction(317*11990, 200)-Fraction(ganancia, 65536) < 16981
    assert (1 << 17000)-(1 << 16981) >= 1 << 16999
    r = n-2400
    tiempo = 417321+63+ancho*(m+1)
    assert tiempo == 436430
    assert tiempo-2*r >= 400000+6
    assert 70500000+416*(d+r+1) <= 861*400000
    assert (1 << 15201) <= 3**r < (1 << 15202)
    assert (1 << (d+r+251294)) < 3**(d+r) <= (1 << (d+r+251295))
    for reserva, precio, entrada in [(251295, 674804, 1091459), (0, 423509, 840164)]:
        altura = reserva+13+l+tiempo-15201
        assert altura+266-16999 == precio
        assert altura+399922 == entrada
    print("constantes, tiempos y recargos correctos")


def nuevo_corte():
    d, k, h = 414854, 17056, 18950
    # Cota por la serie de 2 arctanh(1/3) y su resto geométrico.
    a = sum(Fraction(2, (2*j+1)*3**(2*j+1)) for j in range(10))
    b = a + Fraction(9, 8)*Fraction(2, 21*3**21)
    assert 285*d - 10000*k*b >= 10000
    assert 285*(d-2048) <= 10000*(k-76)*a
    assert (k+27)*1250 <= h*1127 and ((d+1)*4 << h) <= 1 << 19000
    assert 3**2048 <= (1 << (2048+1200))
    assert (d+1)**2*(2*d+20) <= 1 << 60
    assert 10000+285*d <= 10000*(1 << 14)
    assert k-14-1 == 17041
    assert (d+1)*(2*d+19001) < 1 << 41
    assert (d+1) << 10000 < 1 << 10020
    assert (1 << 17000)-(1 << 16981)-(1 << 10020) >= 1 << 16999
    assert (1 << (2100+1228)) <= 3**2100 <= (1 << (2100+1229))
    assert d+2 <= 1 << 28 and 2 <= 1 << 28
    assert (440229+1229+13)+399922 == 841393
    assert (440229+1229+13)+266-16999 == 424738
    print("descarte, presupuestos y márgenes verificados")


def dos_lotes(u, pesos, k, d, w, umbral):
    assert u >= w*(d+2*umbral+2)
    pila = [(u, 0, 0, Fraction(1), Fraction(1))]
    todas = set()
    total = Fraction(0)
    buenas = bajas = 0
    while pila:
        x, r, e, masa, a = pila.pop()
        escala = Fraction(1 << e, 3**r)
        assert escala*(u+1) <= x+(r+1)*a
        if escala*w < 1:
            assert a == 1
            assert x <= escala*u
            assert x+(d+1) >= escala*(u+1)
            bajas += 1
        else:
            assert a <= escala*w
            assert a*(2*umbral+1) <= x
            if r != d and masa*(1 << k) > 1:
                principal = pesos[4*x//3 % len(pesos)]*76917044
                base = pesos[x//3 % len(pesos)] << 28
                q = min(Fraction(1), Fraction(principal, base))
                pila.append((4*x, r, e+2, masa*q, 4*a))
                if q < 1:
                    z = (2*x-1)//3
                    assert z%3
                    j = 1+(z%3 == 1)
                    pila.append((z << (j-1), r+1, e+j, masa*(1-q),
                                 max(Fraction(1), a*(1 << j)/3)))
                continue
            z = impar(x)
            for _ in range(r):
                assert z > umbral
                z = s(z)
            assert z == impar(u)
            buenas += 1
        assert (x, r, e) not in todas
        todas.add((x, r, e))
        reloj(u, x, r, e)
        total += masa
    assert total == 1
    return buenas, bajas


def ramas(u, pesos, k, d):
    def peso(x):
        return pesos[x//3 % len(pesos)]

    pila = [(u, 0, 0, Fraction(1), Fraction(1))]
    hojas, restos = set(), set()
    total = Fraction(0)
    mayor = 0
    h = ((k+27)*1250+1126)//1127
    modulo = 3**11991
    while pila:
        x, r, e, masa, a = pila.pop()
        assert x%3 == 2 and 0 < masa <= 1 and 1 <= a <= 4 << h
        assert 3**r*x <= u << e
        assert ((u+1) << e) <= 3**r*(x+(r+1)*a)
        if (1 << k)*masa <= 1 or r == d:
            reloj(u, x, r, e)
            assert (r, e, x) not in hojas
            assert (r, e, x%modulo) not in restos
            hojas.add((r, e, x))
            restos.add((r, e, x%modulo))
            total += masa
            mayor = max(mayor, e)
            continue
        q = min(1, Fraction(76917044*peso(4*x), peso(x) << 28))
        assert 220*q >= 1
        pila.append((4*x, r, e+2, q*masa, a*4))
        if q < 1:
            z, resto = divmod(2*x-1, 3)
            assert resto == 0 and z%3
            f = 4 if z%3 == 1 else 2
            y = z*f//2
            b = 207107160 if f == 4 else 386904479
            assert (peso(x) << 28)*(1-q) <= b*peso(y)
            pila.append((y, r+1, e+f//2, (1-q)*masa, max(Fraction(1), a*f/3)))
    assert total == 1
    assert (285*d-6940*k)*(1 << k) <= len(hojas)*(10000+285*d)
    nombre = u if u.bit_length() < 256 else "3*(2^2000+469)+2"
    print(f"raiz={nombre} hojas={len(hojas)} tiempo_maximo={mayor}")


def contraste(limite):
    palabras = set()
    pares = 0
    for n in range(1, limite+1):
        if n%2 and n%3:
            u = 64*n+21
            assert u%2 and u%3
            assert iterar(t, u, 6) == 3*n+1
            assert t(3*n+1) == t(n) and s(u) == s(n)
        if not n%2:
            continue
        y, r = n, 0
        for e in range(1, 13):
            r += y%2
            y = t(y)
            reloj(y, n, r, e)
            residuo = (y << e) - n*3**r
            if y >= 12 and 0 <= residuo <= 1 << e:
                j = (y-2)//2
                z = n
                for _ in range(r):
                    assert z > j
                    z = s(z)
                palabras.add((n, y, r, e))
                pares += 1-y%2
    assert 0 < pares < len(palabras)
    print(f"palabras={len(palabras)} receptor_par={pares}")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--pesos", required=True, type=Path)
    p.add_argument("--corte", required=True, type=int)
    p.add_argument("--pasos", required=True, type=int)
    p.add_argument("--limite", required=True, type=int)
    a = p.parse_args()
    constantes()
    nuevo_corte()
    contraste(a.limite)
    with a.pesos.open("rb") as f, mmap(f.fileno(), 0, access=ACCESS_READ) as vista:
        with memoryview(vista).cast("I") as pesos:
            assert len(pesos) == 3**17
            for u in (2, 5, 8, 3**18-1, 3**81-1, 3*82109456+2, 3*(2**2000+469)+2):
                ramas(u, pesos, a.corte, a.pasos)
            for w in (1, 2, 4):
                buenas = bajas = 0
                b = 13
                u = w*(a.pasos+2*b+2)
                for x in range(u+2-u%3, u+3*32, 3):
                    bien, mal = dos_lotes(x, pesos, a.corte, a.pasos, w, b)
                    buenas += bien
                    bajas += mal
                print(f"corte={w} umbral={b} protegidas={buenas} bajas={bajas}")
