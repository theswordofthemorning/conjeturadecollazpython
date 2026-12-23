"""Codex B. R82. Busca al primer viajero mayor que conservan las 39
plantillas y que llega a T(x) por la red de 44. Con --fecha superior a 44
se admiten relevos. Ninguna búsqueda con tope prueba inexistencia global.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import runpy
import sys

BASE = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(BASE / "control/CodexBRelevos.py"))
U = runpy.run_path(str(BASE / "control/CodexBPeriodoPropio.py"))
M, W, T, traza, entradas, ficha = (R[n] for n in ("M", "W", "T", "traza", "entradas", "ficha"))
busca, corte = U["busca"], U["corte"]
assert M == U["M"] and W == set(U["PADRES"])
TABLA = (BASE / "cruces/CodexBClasesCriticas.lean").read_text().split("def clases :=")[0]
HUECOS = [(int(r), 3**int(h)) for r, h in re.findall(r"\((\d+),(\d+)\)", TABLA)]
assert len(set(HUECOS)) == len(HUECOS) == 95
RESTOS = (BASE / "cruces/CodexBRestosDeEntrada.lean").read_text().split("set_option")[0]
RESTOS = [int(x) for t in re.findall(r":= \[([\d,\s]+)\]", RESTOS) for x in t.split(",")]
assert len(RESTOS) == 63


def pasa(z):
    """Criterio R76, sólo para los no múltiplos de tres."""
    assert z % 3
    return z % M in W or all(z % q != r for r, q in HUECOS)


def opciones(z, tope):
    """Enumera por fecha. Más allá de 44 se prueba una vez cada sufijo
    hasta su primer encuentro con una ventana de 44. Repetir un punto ya
    probado sólo daría una fecha mayor para los mismos candidatos.
    """
    yield from entradas(z, 1, min(tope, 44))
    vistos, capa = {z}, [z]
    for extra in range(1, tope-44+1):
        nueva = []
        for v in capa:
            pares = [2*v]
            if v % 3 == 2 and v % 9 != 5:
                pares.append((2*v-1)//3)
            for w in pares:
                if w in vistos or not pasa(w):
                    continue
                vistos.add(w)
                nueva.append(w)
                for d, y in entradas(w, 44, 44):
                    yield extra+d, y
        capa = nueva
        if not capa:
            return


def primera(x, tope):
    for d, y in opciones(T(x), tope):
        if y > x and busca(y) is None:
            return d, y
    return None


def lectura(x):
    """Si no cabe ninguna entrada y la ventana binaria es cero,
    acorta hasta el primer módulo ternario que lo demuestra.
    """
    b, h = corte(x % M)
    if b == 0:
        for j in range(3, 9):
            if all((3*x+1-a) % 3**j for a in RESTOS):
                assert busca(x) is None
                return 0, j-3
    return b, h


def escalas(x, d, y):
    z, p = traza(y, d)
    assert z == T(x) and y > x and y % M in W and x % M in W
    assert busca(y) is None
    j, k = d-1, p-1
    assert 0 <= k <= j and 3**k < 2**j
    a, b = lectura(x)
    c, e = lectura(y)
    i, h = max(a, c-j), max(b, e+k)
    if d > 44:
        h = max(h, k+27-traza(y, 44)[1])
    return i, h, i+j, h-k


def prueba(x, d, y, n):
    i, h, j, k = escalas(x, d, y)
    a, b = x+M*2**i*3**h*n, y+M*2**j*3**k*n
    assert a < b and traza(b, d)[0] == T(a)
    assert (busca(a) is None) == (busca(x) is None) and busca(b) is None
    v = y
    w = b
    for l in range(d):
        if l >= 44:
            assert pasa(v) and pasa(w)
        v, w = T(v), T(w)
    return a, b


def mostrar(x, d, y, n):
    i, h, j, k = escalas(x, d, y)
    a, b = prueba(x, d, y, n)
    print("Base", ficha(x), "y", ficha(y))
    print("Índices", f"{x//M} + 2^{i}·3^{h}·n", "y", f"{y//M} + 2^{j}·3^{k}·n")
    print("Fechas", 1, d, "con", traza(y, d)[1], "impares en el segundo camino")
    print("Copia", n, ficha(a), "y", ficha(b), "punto común", T(a))
    print("¿Las 39 conservan al pequeño?", "Sí" if busca(a) is None else "No")
    print("Las 39 conservan al mayor. El encuentro descarta al mayor como mínimo.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--padre", type=int)
    p.add_argument("--indice", type=int, default=0)
    p.add_argument("--copia", type=int, default=1)
    p.add_argument("--fecha", type=int, default=44)
    a = p.parse_args()
    if not __debug__ or min(a.indice, a.copia) < 0 or a.fecha <= 0:
        p.error("Se requieren comprobaciones activas, fecha positiva e índices no negativos")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if a.padre is not None:
        if a.padre not in W:
            p.error("El padre debe estar en la lista de los 6800")
        x = a.padre+M*a.indice
        f = primera(x, a.fecha)
        if f is None:
            print("Pendiente. No se encontró pareja hasta la fecha", a.fecha)
        else:
            mostrar(x, *f, a.copia)
        return
    histograma = Counter()
    limite = 0
    ejemplos = []
    dos = 0
    for r in sorted(W):
        x = r+M*a.indice
        f = primera(x, a.fecha)
        if f is None:
            continue
        d, y = f
        histograma[d] += 1
        prueba(x, d, y, a.copia)
        dos += int(busca(x) is None)
        if d > limite:
            limite = d
            ejemplos.clear()
        if d == limite:
            ejemplos.append((x, d, y))
    print("Índice del pequeño", a.indice, "tope de fecha", a.fecha)
    print("Padres con pareja", sum(histograma.values()), "de", len(W))
    print("Ambos mínimos de la red anterior", dos)
    print("Primera fecha del mayor, cantidad de padres")
    for d, m in sorted(histograma.items()):
        print(d, m)
    if ejemplos:
        print("Cantidad en la fecha máxima y primer ejemplo", len(ejemplos))
        mostrar(*ejemplos[0], a.copia)
    print("Ejemplo de la prueba en Lean")
    mostrar(327679, 28, 9195199, a.copia)


if __name__ == "__main__":
    main()
