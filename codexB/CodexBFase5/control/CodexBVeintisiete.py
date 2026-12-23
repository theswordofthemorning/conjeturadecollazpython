"""Codex B. Reuniones en 28 y 1 antes de bajar.
--lista 327679 111 65535 327679 construye una ruta exacta.
--tritos H --resto B fija t = B módulo 3^H en el primer padre.
--reservar pide que el primero quede aislado en 39 y sea mínimo en 16.
--fila N elige la copia. Con --continuar queda libre el final.
--entero Y o --padre R --indice T reduce un viajero dado.
Sin opciones se verifican los sufijos y las fórmulas de transporte.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy
import sys

BASE = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(BASE / "control/CodexBRelevos.py"))
M, W, T, P, G, ficha, traza = (R[k] for k in ("M", "W", "T", "P", "G", "ficha", "traza"))
VIEJA = runpy.run_path(str(BASE / "control/CodexBRedDieciseis.py"))
DOS, TRES = 2**27, 3**17
PESOS = tuple(range(11, 17))
COLUMNAS = (0, 1, 3, 6, 7)
ELEGIDAS = {
    11: (1087, 1823, 82, 927, 95),
    12: (530, 9, 25, 431, 59),
    13: (2, 28, 72, 156, 177),
    14: (8, 88, 224, 472, 528),
    15: (32, 272, 704, 1416, 1600),
    16: (128, 848, 168, 160, 832),
}


def peso_alto(q, p):
    for j in range(17, 28):
        p += q % 2
        if 3**p <= 2**j:
            return False
        q = T(q)
    return p == 18


def acepta(q, p, i):
    if not peso_alto(q, p):
        return False
    for j in range(3):
        y = q+2048*j
        if p < 16 or y % 3 == 2:
            if traza(y, 11)[0] % 27 != 3*i+1:
                return False
    return True


@lru_cache(None)
def opciones(p, i):
    return tuple(q for q in range(2048) if acepta(q, p, i))


def pareja(r, s, q=None):
    """Y=P_r(u+2^27 n) se encuentra con X=P_s(v+3^17 n)."""
    g, p = G[r]
    i = s % 9
    if q is None:
        q = ELEGIDAS[p][COLUMNAS.index(i)]
    assert acepta(q, p, i)
    a = (q-g)*pow(3, -p-2, 2048) % 2048
    z = traza(g+3**(p+2)*a, 11)[0]
    assert (z-3*s-1) % 27 == 0
    k = ((3*s+1-z)//27)*pow(3, -17, 65536) % 65536
    u = a+2048*k
    v, f = divmod(z+3**20*k-3*s-1, 3*M)
    assert f == 0 and 0 <= u < DOS and 0 <= v < TRES
    assert siguiente(P(r, u)) == P(s, v)
    return u, v


def siguiente(y):
    """Se usa el criterio de pendiente en todos los prefijos."""
    assert y > 0 and y % M in W
    z, p = y, 0
    for j in range(1, 28):
        p += z % 2
        z = T(z)
        if 3**p <= 2**j:
            return None
        assert z > y
    if p != 18 or z % 3 != 1:
        return None
    x = (z-1)//3
    if x % M not in W:
        return None
    assert 0 < x < y < T(z) and T(z) == T(x)
    return x


def cadena(y):
    while True:
        yield y
        x = siguiente(y)
        if x is None:
            break
        y = x


def regla(lista, h=0, b=0, parar=True, *, sufijo=None, bits_final=11):
    """Devuelve t inicial, paso, índice final y paso. Los índices se
    desplazan por el mismo parámetro entero n, empezando en cero.
    """
    assert lista and all(r in W for r in lista) and h >= 0 and 0 <= b < 3**h
    a, d, v, e = 0, 1, 0, 1
    for r, s in zip(lista, lista[1:]):
        c, w = pareja(r, s, None if sufijo is None else sufijo(r, s))
        k = (c-v)*pow(e, -1, DOS) % DOS
        j, f = divmod(v+e*k-c, DOS)
        assert f == 0 and 0 <= j < e
        a, d, v, e = a+d*k, d*DOS, w+TRES*j, TRES*e
        assert 0 <= a < d and 0 <= v < e
    if parar:
        g, p = G[lista[-1]]
        assert bits_final >= 11
        m = 1 << bits_final
        c = -g*pow(3, -p-2, m) % m
        k = (c-v)*pow(e, -1, m) % m
        a, d, v, e = a+d*k, d*m, v+e*k, e*m
        assert traza(P(lista[-1], v), 16)[0] % m == 0
    k = (b-a)*pow(d, -1, 3**h) % 3**h
    a, d, v, e = a+d*k, d*3**h, v+e*k, e*3**h
    assert 0 <= a < d and 0 <= v < e and a % 3**h == b
    return a, d, v, e


def caso(lista, n, h=0, b=0, parar=True, mostrar=True):
    a, d, v, e = regla(lista, h, b, parar)
    y = P(lista[0], a+d*n)
    inicial = y
    if mostrar:
        print("Índices inicial y final con parámetro n")
        print(a, "+", d, "· n")
        print(v, "+", e, "· n")
        print("Copia", n, "resto del índice inicial", b, "módulo", 3**h)
    for i, r in enumerate(lista):
        if i:
            y = siguiente(y)
        assert y % M == r
        if mostrar:
            print(i, ficha(y))
    assert y == P(lista[-1], v+e*n)
    assert traza(inicial, 27*(len(lista)-1)+1)[0] == T(y)
    if parar:
        assert siguiente(y) is None
    if mostrar:
        print("Fin exacto de la regla" if parar else "Final libre", "punto común", T(y))
    return inicial, y


def reserva(r):
    """Uno de los 72 restos seguros. Hay al menos uno por columna."""
    objetivo = 46 if r % 9 == 1 else r % 9
    b = (objetivo-r)//9*pow(2, -16, 27) % 27
    assert P(r, b) % 243 == objetivo
    return b


def resumen():
    print("Peso, cantidades de sufijos para los restos", *COLUMNAS, "y total binario por padre")
    assert set(G) == W
    assert all(g % 3 == 2 for g, p in G.values() if p == 16)
    assert Counter(r % 9 for r in W) == Counter(dict.fromkeys(COLUMNAS, 1360))
    for p in PESOS:
        k = [len(opciones(p, i)) for i in COLUMNAS]
        print(p, *k, 1360*sum(k))
        for i, q in zip(COLUMNAS, ELEGIDAS[p]):
            assert q in opciones(p, i)
    # El producto completo está demostrado en Lean. Aquí se coteja
    # cada padre en ambos extremos y cada uno de los 30 tipos.
    muestras = {i: min(r for r in W if r % 9 == i) for i in COLUMNAS}
    pesos = {p: min(r for r in W if G[r][1] == p) for p in PESOS}
    n = 0
    for r in sorted(W):
        for s in muestras.values():
            u, v = pareja(r, s)
            assert siguiente(P(r, u+DOS)) == P(s, v+TRES)
            n += 1
        for s in pesos.values():
            u, v = pareja(s, r)
            assert siguiente(P(s, u+DOS*1234)) == P(r, v+TRES*1234)
            n += 1
    print("Contrastes de parejas con dos filas", n)
    for lista in ([327679], [327679, 111], [327679, 327679], [327679, 111, 65535, 327679]):
        caso(lista, 0)
        caso(lista, 1234, 11, 123, True, False)
    caso(sorted(W)[:150], 2, 8, 987, True, False)
    print("Contraste de una lista de 150 padres, correcto")
    for lista in ([327679, 111, 65535, 327679], sorted(W)[:150]):
        y, _ = caso(lista, 0, 3, reserva(lista[0]), True, False)
        assert VIEJA["reduce"](y, True) == y
    assert all(0 <= reserva(r) < 27 for r in W)
    print("Tres tritos para conservar al primero en 39 y 16, correcto")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--lista", nargs="+", type=int)
    g.add_argument("--entero", type=int)
    g.add_argument("--padre", type=int)
    p.add_argument("--indice", type=int, default=0)
    p.add_argument("--tritos", type=int, default=0)
    p.add_argument("--resto", type=int, default=0)
    p.add_argument("--fila", type=int, default=0)
    p.add_argument("--reservar", action="store_true")
    p.add_argument("--continuar", action="store_true")
    a = p.parse_args()
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if min(a.indice, a.tritos, a.fila, a.resto) < 0 or a.resto >= 3**a.tritos:
        p.error("Índices no negativos y resto entre cero y 3^h menos uno")
    if a.indice and a.padre is None:
        p.error("--indice requiere --padre")
    if a.lista is not None:
        if not set(a.lista) <= W:
            p.error("Todos los padres deben pertenecer a los 6800")
        if a.reservar:
            if a.tritos or len(a.lista) < 2:
                p.error("--reservar requiere al menos un cruce y fija sus propios tritos")
            a.tritos, a.resto = 3, reserva(a.lista[0])
        y, _ = caso(a.lista, a.fila, a.tritos, a.resto, not a.continuar)
        if a.reservar:
            assert VIEJA["reduce"](y, True) == y
            print("Primero aislado en 39 y mínimo en 16")
    elif a.reservar or a.tritos or a.resto or a.fila or a.continuar:
        p.error("Las opciones de construcción requieren --lista")
    elif a.entero is not None or a.padre is not None:
        if a.padre is not None and a.padre not in W:
            p.error("Padre fuera de los 6800")
        y = a.entero if a.padre is None else P(a.padre, a.indice)
        if y <= 0 or y % M not in W:
            p.error("El viajero debe pertenecer a los 6800 padres")
        for i, x in enumerate(cadena(y)):
            print(i, ficha(x), "¿conservado por las dos lecturas anteriores?",
                  "Sí" if VIEJA["reduce"](x, True) == x else "No")
        print("Alcanzado el final de la regla de 28 y 1 con peso 18")
    else:
        resumen()


if __name__ == "__main__":
    main()
