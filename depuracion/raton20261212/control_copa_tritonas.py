"""Audita qué pide cada fila y comprueba visitantes con palabras fijas."""
import argparse
from collections import Counter
from math import comb
from pathlib import Path

from control_nucleo import seguir


def recorrido(x, limite):
    peso = 0
    for j in range(limite + 1):
        yield j, x, peso
        peso += x % 2
        x = (3*x + 1)//2 if x % 2 else x//2


def testigo(a, b):
    # A = 9 por una potencia de dos. Si una sola pareja de palabras
    # sirve en toda la fila, i <= h y j <= i+3 (véase la nota).
    h = (a & -a).bit_length() - 1
    assert a == 9 << h
    sitios = {}
    for i, valor, peso in recorrido(b, h):
        sitios.setdefault(valor, []).append((i, a * 3**peso >> i))
    opciones = []
    for inicial in range(1, b):
        for j, valor, peso in recorrido(inicial, h + 3):
            for i, pendiente in sitios.get(valor, ()):
                factor, resto = divmod(pendiente, 3**peso)
                if resto == 0 and factor << j <= a:
                    assert j <= i + 3
                    opciones.append((i, j, factor << j, inicial))
    return min(opciones, default=None)


def comparar(a, b, c, d):
    if c <= a and d < b:
        return "<"
    if c >= a and d > b:
        return ">"
    assert (c, d) == (a, b)
    return "="


def tabla(archivo):
    primeros = Counter()
    todos = Counter()
    once = []
    for linea in archivo.read_text(encoding="utf-8").splitlines():
        a, b, palabra = linea.split()
        a, b = int(a), int(b)
        camino = seguir(a, b, palabra, 2187)
        usos = 0
        for i, letra in enumerate(palabra):
            if letra not in "67":
                continue
            c, d = camino[i + (letra == "7")]
            sentido = comparar(a, b, c, d)
            todos[sentido] += 1
            assert 384*c >= a and 384*d > b
            if usos == 0:
                primeros[sentido] += 1
                assert all(x >= a and y >= b for x, y in camino[:i+1])
                assert 96*c >= a and 96*d > b
                if sentido == "<":
                    assert letra == "7" and i == len(palabra) - 1
                    once.append((a, b, c, d))
            usos += 1
        if not usos:
            primeros["libre"] += 1
    print("Primera petición", sorted(primeros.items()))
    print("Todas las peticiones", sorted(todos.items()))
    assert primeros == {"libre": 136, "<": 11, "=": 24, ">": 233}
    assert todos == {"<": 67, "=": 24, ">": 861}
    lean = Path(__file__).with_name("CopaTritonas.lean").read_text(encoding="utf-8")
    for a, b, c, d in once:
        assert f"(n={a}*v+{b} ∧ z={c}*v+{d})" in lean
        r = ((729*d + 1) & -(729*d + 1)).bit_length() - 1
        assert c % (4 << r) == 0 and ((729*d + 1) >> r) % 4 == (-1)**r % 4
        assert a % c == 0 and (a//c)*d == b + 1
        for v in (0, 1, 17, 2**128):
            n, z = a*v + b, c*v + d
            dest = list(recorrido(729*z, r + 2))[-1][1]
            assert any(y == dest for _, y, _ in recorrido(n, 12))
        mejor = testigo(a, b)
        assert bool(mejor) == (b % 3 == 2 or b % 9 == 4)
        print(a, b, c, d, "r", r, "visita", mejor)


def rotaciones(h):
    # Compara la cuenta por prefijos con los orígenes reales del intervalo.
    k = next(p for p in range(h + 1) if 3**p >= 2**h)
    palabras = [1]
    for i in range(1, h + 1):
        fila = [0] * (i + 1)
        for p, cantidad in enumerate(palabras):
            for q in (p, p+1):
                if 3**q >= 2**i:
                    fila[q] += cantidad
        palabras = fila
    directas = 0
    for n in range(1, 2**h + 1):
        for j, x, p in recorrido(n, h):
            if 3**p < 2**j:
                break
            assert x >= n
        else:
            directas += p == k
    assert directas == palabras[k] and h*directas >= comb(h, k)
    print("h, k, palabras, binomial", h, k, directas, comb(h, k))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archivo", type=Path)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if not __debug__ or args.hasta < 1:
        parser.error("Se necesitan aserciones y longitud positiva")
    tabla(args.archivo)
    for largo in range(1, args.hasta + 1):
        rotaciones(largo)
