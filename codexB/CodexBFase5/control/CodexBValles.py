"""Codex B · R199–211. El lector de las cuatro filas y la red de valles.

Sin argumentos coteja T, las cuatro filas y la cancelación de subidas.
Con un entero muestra el viaje por valles. --valle interpreta la entrada
como coordenada r de 4r-1. Los topes de exploración sólo pertenecen
a este programa. Ningún tope agotado recibe un veredicto matemático.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import runpy

RED = runpy.run_path(str(Path(__file__).with_name("CodexBRedFuncional.py")))
M, T, W = (RED[k] for k in ("M", "T", "W"))
assert __debug__


def toma(x):
    assert x > 0
    while x > 1 and x % 4 != 3:
        # Agrupa las mitades sin tocar ningún posible 11.
        x = x // (x & -x) if x % 2 == 0 else (3*x+1)//4
    return (x+1)//4


def valor(r):
    assert r >= 0
    return 4*r-1 if r else 1


def sigue(r):
    if r % 2 == 0:
        return 3*(r//2)
    if r % 8 == 7:
        return 9*(r//8)+8
    if r % 4 == 1:
        return toma(9*(r//4)+2)
    return toma(27*(r//8)+10)


def directo(r):
    """Desde el 11 hasta el primero de los siguientes 11 o el 1."""
    z = T(valor(r))
    n = 1
    while z != 1 and z % 4 != 3:
        z = T(z)
        n += 1
        if n > 100000:
            raise ArithmeticError("Se agotó el tope de comprobación directa.")
    return (z+1)//4, n


def entra(r):
    return r % 3 == 0 or r % 9 == 8


def sube(r):
    return r % 2 == 0 or r % 8 == 7


def valle(r):
    return not entra(r) and sube(r)


def alto(r):
    return entra(r) and not sube(r)


def previo(r):
    assert r and entra(r)
    j = 2*(r//3) if r % 3 == 0 else 8*(r//9)+7
    assert 0 < j < r and sigue(j) == r
    return j


def normal(r):
    while r and not valle(r):
        s = previo(r) if entra(r) else sigue(r)
        assert s < r
        r = s
    return r


def puente(r, limite=100000):
    """Devuelve cima, salida sin cancelar, destino y número de subidas."""
    assert valle(r)
    k = r
    for n in range(limite):
        if sube(k):
            k = sigue(k)
        else:
            assert alto(k) and normal(k) == r and n > 0
            s = sigue(k)
            assert s < k and 32*s <= 27*k+7
            return k, s, normal(s), n
    raise ArithmeticError("No se vio una cima dentro del tope elegido.")


def ruta(r, limite=100000):
    z = normal(r)
    for _ in range(limite):
        if not z:
            return
        k, s, y, n = puente(z)
        yield z, k, s, y, n
        z = y
    raise ArithmeticError("La exploración por valles alcanzó su tope.")


def original(r, limite=100000):
    """Proyección de una órbita real sin volver a arrancar en sus mínimos."""
    for _ in range(limite):
        if not r:
            return
        s, n = directo(r)
        assert s == sigue(r)
        if alto(r):
            yield normal(r), r, s, normal(s)
        else:
            assert normal(r) == normal(s)
        r = s
    raise ArithmeticError("Se agotó el tope de lectura del viaje.")


def coteja(r):
    a = list(original(r))
    b = list(ruta(r))
    assert a == [f[:4] for f in b]
    return b


VALLES = tuple(i for i in range(72) if valle(i))
ALTOS = tuple(i for i in range(72) if alto(i))
ABIERTOS = tuple(i for i in VALLES if i % 8 != 6)
CUATRO = tuple(i for i in ABIERTOS if i % 9 == 5)


def ejemplo(r):
    z = normal(r)
    print("índice", r, "entero", valor(r), "representante", z, "clase", z % 72)
    print("origen cima salida destino subidas")
    for f in coteja(r):
        print(*f)


def repaso():
    print("R199–211 | Todas las cantidades son enteras. T ataja la mitad tras el impar.")
    print("Valles", len(VALLES), *VALLES)
    print("Cimas", len(ALTOS), *ALTOS)
    print("Cimas 1 mod 4", *(k for k in ALTOS if k % 4 == 1))
    print("Descenso inmediato", *(a for a in VALLES if a % 8 == 6))
    print("Cuatro", *CUATRO)
    assert tuple(map(len, (VALLES, ALTOS, ABIERTOS, CUATRO))) == (25, 12, 20, 4)
    assert CUATRO == (23, 32, 50, 68)
    assert toma(1) == sigue(0) == normal(0) == 0
    for r in range(1, M+1):
        assert toma(valor(r)) == r
        s, _ = directo(r)
        assert s == sigue(r)
        if sube(r):
            assert r < s and entra(s) and previo(s) == r
        else:
            assert s < r and 32*s <= 27*r+7
        if r % 8 == 3:
            assert alto(3*r) and sigue(3*r) == s
        y = normal(r)
        assert y <= r and (y == 0 or valle(y)) and normal(y) == y
        if not alto(r):
            assert y == normal(s)
        if valle(r) and r % 8 == 6:
            k, _, v, _ = puente(r)
            assert 2*k == 3*r and v < r and 32*v <= 27*r+6
    print("Contraste T y cuatro filas, índices de 1 a", M, "incluidos")
    # Sólo el representante t=0 de cada padre.
    formas, grados = Counter(), Counter()
    destinos = set()
    for w in sorted(W):
        r = (w+1)//4
        assert w == valor(r) and T(T(w)) == 9*r-1 and toma(w) == r
        z = normal(r)
        fo = coteja(r)
        formas[z % 72 if z else 0] += 1
        grados[len(fo)] += 1
        destinos.add(z)
    print("Raíz → 6800 padres, sólo t=0. Distintas coordenadas tras cancelar", len(destinos))
    print("Clase y cantidad", sorted(formas.items()))
    print("Puentes y cantidad", sorted(grados.items()))
    assert sum(grados.values()) == 6800
    print("Par que descarta inyectividad de puentes ascendentes")
    assert puente(7)[:3] == (27, 23, 23) and puente(16)[:3] == (81, 23, 23)
    ejemplo(7)
    ejemplo(16)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("entero", type=int, nargs="?")
    p.add_argument("--valle", action="store_true")
    a = p.parse_args()
    if a.entero is None:
        repaso()
    elif a.entero > 0:
        ejemplo(a.entero if a.valle else toma(a.entero))
    else:
        p.error("Se requiere una entrada positiva.")
