"""Contraste del prefijo común en una muestra finita de visitantes."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def avanzar(x, n):
    w = 0
    for _ in range(n):
        w += x % 2
        x = x//2 + (x % 2)*(x+1)
    return x, w


def minimo(n):
    k = -16
    while 2**n*3**max(-k, 0) > 2**16*3**max(k, 0):
        k += 1
    return k


def pareja(x, y, g):
    return g, (y+1)*3**max(g, 0)-(x+1)*3**max(-g, 0)


def mover(g, d, i):
    j = (i+d) % 2
    h = g+i-j
    e = 3**(i+max(-h, 0)-max(-g, 0))*d
    e += 3**max(h, 0)*(1-j)-3**max(-h, 0)*(1-i)
    assert e % 2 == 0
    return h, e//2


def preparar(a, tope, objetivo, lados):
    x, w = avanzar(a, 16)
    semillas = {35655, 459759, 27, 65535, a//2}
    semillas.update(range(1, lados+1))
    semillas.update(range(a-lados, a))
    datos = []
    for z in sorted(semillas):
        if not 0 < z < a:
            continue
        for n in range(tope+1):
            k = minimo(n)
            y, u = avanzar(z, n)
            g, d = pareja(x, y, w+k-u)
            assert g > 0 or d > 0 or d <= -(2**(-g))
            datos.append((z, n, k, g, d))
    estados = [(g, d) for z, n, k, g, d in datos]
    j = 0
    while j < 1 or any(g <= objetivo and d for g, d in estados):
        j += 1
        estados = [mover(g, d, 1) for g, d in estados]
    quietos = sum(d == 0 for g, d in estados)
    estados = [mover(g, d, 0) for g, d in estados]
    l = 0
    while l < 1 or min(g for g, d in estados) < objetivo:
        l += 1
        estados = [mover(g, d, 1) for g, d in estados]
    # Realizar la misma palabra en enteros con un múltiplo impar común.
    D = 3**max(0, minimo(tope)-2)
    u = -pow(3, -j, 2**(l+1))
    total = j+1+l
    mod = 2**total
    v = (2**j*u-1-x)*pow(3**(w+2)*D, -1, mod) % mod
    for s in (v, v+mod):
        origen = a+589824*D*s
        sitio = avanzar(origen, 16)[0]
        assert avanzar(sitio, j)[1] == j
        assert avanzar(sitio, j)[0] % 2 == 0
        fin, peso = avanzar(sitio, total)
        assert peso == j+l
        for (z, n, k, g, d), estado in zip(datos, estados):
            B, r = divmod(2**n*9*D, 3**max(k, 0))
            B *= 3**max(-k, 0)
            assert not r and 0 < B <= 589824*D
            entrada = z+B*s
            assert 0 < entrada < origen
            y, u = avanzar(entrada, n)
            assert pareja(sitio, y, w+k-u) == (g, d)
            final, otros = avanzar(y, total)
            h = g+peso-otros
            assert pareja(fin, final, h) == estado and h >= max(objetivo, g-1)
    print(a, tope, objetivo, len(datos), min(e[3] for e in datos),
          j, quietos, l, min(g for g, d in estados), sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", required=True, type=Path)
    parser.add_argument("--padres", required=True, type=int, nargs="+")
    parser.add_argument("--hasta", required=True, type=int)
    parser.add_argument("--objetivo", required=True, type=int)
    parser.add_argument("--lados", required=True, type=int)
    op = parser.parse_args()
    with op.tabla.open(encoding="utf-8") as datos:
        elegidos = {int(r["padre"]): int(r["representante"]) for r in DictReader(datos)}
    print("a,hasta,objetivo,visitantes,minima,J,quietos,L,final")
    for r in op.padres:
        preparar(elegidos[r], op.hasta, op.objetivo, op.lados)


if __name__ == "__main__":
    main()
