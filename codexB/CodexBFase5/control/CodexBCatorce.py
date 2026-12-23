"""Uves a 14 y 28 pasos de T. Apertura, reducción y lectura en ambos sentidos.

--desde toma el entero inicial y el tiempo en T. --recuperar toma la
última V y el tiempo en T. --padres y --saltos construyen una fila.
--letras representa una lista de las nueve etiquetas de la tabla interior.
Sin opciones se hace el contraste exhaustivo de las 1 224 000 aperturas.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy
import sys

R = runpy.run_path(str(Path(__file__).with_name("CodexBListaCorta.py")))
M, PADRES, ORIGEN, INVERSA, PESOS, V, Enlace, trazo, par, PUERTA = (
    R[n] for n in ("M", "PADRES", "ORIGEN", "INVERSA", "PESOS",
                   "V", "Enlace", "trazo", "par", "PUERTA"))
A, B = 1 << 14, 3**9
MARCA = {82: 0, 58: 1, 10: 3, 46: 6, 22: 7}
Q = {r: trazo(r, 14)[:2] for r in PADRES}
EMITE = {r: MARCA[z % 108] for r, (z, p) in Q.items() if p >= 10 and z % 108 in MARCA}
COLUMNA = (1, 3, 7)
TABLA = {
    0: (47871, 46719, 166527),
    1: (310015, 308863, 428671),
    3: (244479, 243327, 363135),
    7: (113407, 112255, 232063),
}


def medio(r, s):
    a = EMITE.get(r)
    return TABLA[a][COLUMNA.index(s % 9)] if a is not None and s % 9 in COLUMNA else None


@lru_cache(maxsize=24576)
def corta(r, s):
    if EMITE.get(r) != s % 9 or s not in ORIGEN:
        raise ValueError(f"No existe el corte de 14 entre {r} y {s}")
    t, p = Q[r]
    assert (t-V(s)) % 108 == 0
    u, v = par(t//108, V(s)//108, A, 3**(p-1))
    return Enlace(u, v, 14, p-1)


def compone(f, g):
    i = (g.u-f.v)*pow(3, -f.h, 1 << g.b) % (1 << g.b)
    j, cero = divmod(f.v+3**f.h*i-g.u, 1 << g.b)
    assert cero == 0 and 0 <= j < 3**f.h
    return Enlace(f.u+(i << f.b), g.v+3**g.h*j, f.b+g.b, f.h+g.h)


def pieza(r, s, pasos):
    if pasos == 14:
        return corta(r, s)
    if pasos == 28:
        return R["enlace"](r, s)
    raise ValueError("Cada duración debe ser 14 o 28")


def abrir(lista):
    resultado = []
    for r, s, d in lista:
        m = medio(r, s) if d == 28 else None
        if m is None:
            resultado.append((r, s, d))
        else:
            resultado.extend(((r, m, 14), (m, s, 14)))
    return resultado


def doble(izq, der):
    r, m, d = izq
    w, s, e = der
    return d == e == 14 and m == w == medio(r, s)


def reducir(abierta):
    """Número de escrituras y una de longitud mínima."""
    anterior, cuenta = 1, 1
    for a, b in zip(abierta, abierta[1:]):
        anterior, cuenta = cuenta, cuenta + (anterior if doble(a, b) else 0)
    resultado = []
    j = 0
    while j < len(abierta):
        a = abierta[j]
        if j+1 < len(abierta) and doble(a, abierta[j+1]):
            resultado.append((a[0], abierta[j+1][1], 28))
            j += 2
        else:
            resultado.append(a)
            j += 1
    assert abrir(resultado) == abierta
    return cuenta, resultado


def construye(lista):
    if not lista:
        raise ValueError("Se necesita al menos un enlace")
    previo = lista[0][0]
    e = Enlace(0, 0, 0, 0)
    for r, s, d in lista:
        if previo != r:
            raise ValueError("Las etiquetas no forman una lista continua")
        e = compone(e, pieza(r, s, d))
        previo = s
    return e


def siguiente14(x):
    r, t = x % M, x // M
    if r not in EMITE:
        return None
    a, p = Q[r]
    y, c = divmod(a-1+36*(3**p)*t, 3)
    if c or y % M not in ORIGEN:
        return None
    assert x < y and EMITE[r] == y % 9
    return y


def anterior14(y):
    if y <= 0 or y % M not in ORIGEN:
        return None
    g = (9*y+5)//4
    for p in PESOS:
        t, a = divmod(g, 3**(p+2))
        r = INVERSA.get((p, a))
        if r is not None:
            x = r+M*t
            return x if siguiente14(x) == y else None
    return None


def anteriores(z):
    corto = anterior14(z)
    largo = R["anterior"](z)
    if largo is not None and medio(largo % M, z % M) is not None:
        assert corto == siguiente14(largo)
        largo = None
    return corto, largo


def hacia_adelante(x, pasos):
    if x <= 0 or x % M not in ORIGEN or pasos < 0 or pasos % 14:
        return None
    lista = []
    while pasos:
        d, y = 14, siguiente14(x)
        if y is None:
            d, y = 28, R["siguiente"](x)
        if y is None or d > pasos:
            return None
        lista.append((x % M, y % M, d))
        pasos -= d
        x = y
    return x, lista


def recuperar(v, pasos):
    z, c = divmod(v-1, 3)
    if c or z <= 0 or z % M not in ORIGEN or pasos < 0 or pasos % 14:
        return None
    inversa = []
    while pasos:
        corto, largo = anteriores(z)
        if corto is not None and largo is not None:
            a, b = anteriores(corto)
            assert a is None
            if b is not None:
                assert anteriores(largo) == (None, None)
            if pasos == 14 or (pasos > 28 and b is not None):
                largo = None
            else:
                corto = None
        d, x = (14, corto) if corto is not None else (28, largo)
        if x is None or d > pasos:
            return None
        inversa.append((x % M, z % M, d))
        z = x
        pasos -= d
    return z, inversa[::-1]


def codifica(letras):
    if len(letras) < 3 or not set(letras) <= set("137"):
        raise ValueError("Usar al menos tres letras elegidas entre 1, 3 y 7")
    indices = list(map(int, letras))
    lista = [TABLA[a][COLUMNA.index(b)] for a, b in zip(indices, indices[1:])]
    return [(r, s, 14) for r, s in zip(lista, lista[1:])]


def controla(lista, fila=0):
    e = construye(lista)
    abierta = abrir(lista)
    cuenta, reducida = reducir(abierta)
    assert e == construye(abierta) == construye(reducida)
    t = e.u+(fila << e.b)
    x = lista[0][0]+M*t
    z = lista[-1][1]+M*(e.v+3**e.h*fila)
    assert hacia_adelante(x, e.b) == (z, abierta)
    assert recuperar(V(z), e.b) == (x, abierta)
    w, p, _ = trazo(x, e.b)
    assert w == V(z) and p == e.h+1
    viajes = [x]
    for r, s, d in abierta:
        f = pieza(r, s, d)
        t = f.avanza(t)
        y = s+M*t
        a = viajes[-1]
        u = V(a)
        for _ in range(d+f.h):
            anterior = u
            u = V(u) if u & 1 else u//2
            assert u > a
        assert a < y and u == V(y) and anterior == 2*u
        viajes.append(y)
    assert viajes[-1] == z
    return e, cuenta, abierta, reducida, viajes


def muestra(lista, fila):
    e, cuenta, abierta, reducida, viajes = controla(lista, fila)
    print("Bits", e.b, "tritos", e.h, "pasos C", e.b+e.h+1)
    print("Índices de la fila cero", e.u, e.v)
    print("Escrituras", cuenta, "mínimo de enlaces", len(reducida))
    print("Abierta", abierta)
    print("Reducida", reducida)
    print("Viajeros de la fila", fila, *viajes)
    print("Última V", V(viajes[-1]), "pasos T", e.b, "origen recuperado", viajes[0])


def verificar():
    assert Counter(EMITE.values()) == {0: 35, 1: 5, 3: 130, 7: 130}
    destinos = [s for s in PADRES if s % 9 in COLUMNA]
    assert len(EMITE) == 300 and len(destinos) == 4080
    print("Orígenes por fila", sorted(Counter(EMITE.values()).items()))
    print("Destinos", len(destinos))
    for a, fila in TABLA.items():
        for b, m in zip(COLUMNA, fila):
            assert m % 9 == a and EMITE[m] == b and Q[m][1] == 10
            assert trazo(m, 2)[0] % 4096 == PUERTA[b]
    menor, casos = None, 0
    for r in EMITE:
        for s in destinos:
            m = medio(r, s)
            e = R["enlace"](r, s)
            assert e == compone(corta(r, m), corta(m, s))
            x = r+M*e.u
            if menor is None or x < menor[0]:
                menor = (x, r, s)
            casos += 1
    print("Aperturas contrastadas con ambas construcciones", casos)
    assert casos == 1224000
    _, r, s = menor
    print("Menor origen de una apertura de la tabla")
    muestra([(r, s, 28)], 0)
    for s in (27, 91, 111, 159, 511):
        cuenta = Counter()
        for r in PADRES:
            e = R["enlace"](r, s)
            x, z = r+M*e.u, s+M*e.v
            assert recuperar(V(z), 28) == (x, abrir([(r, s, 28)]))
            y, w = anteriores(z)
            if y is None:
                cuenta["sólo 28"] += 1
            elif w is None:
                cuenta["descomponible"] += 1
            else:
                assert recuperar(V(z), 14) == (y, [(y % M, s, 14)])
                t = trazo(x, 14)[0]
                assert t == y or t == 3*y+2
                cuenta["directa" if t == y else "desplazada"] += 1
        print("Destino", s, "fila cero de cada 28", sorted(cuenta.items()))
    for r in EMITE:
        for s in PADRES:
            if EMITE[r] != s % 9:
                continue
            e = corta(r, s)
            x, y = r+M*e.u, s+M*e.v
            assert siguiente14(x) == y and anterior14(y) == x
    print("Entradas de 14 comprobadas en ambas direcciones", 300*1360)
    muestra([(91, 111, 14)], 0)
    muestra(codifica("1377137317"), 0)
    for c in "137":
        lista = codifica(c*22)
        e, n, _, menos, _ = controla(lista)
        assert len(menos) == 10 and n == 10946 and e.b == 280 and e.h == 180
        p = lista[0][0]
        f, g = corta(p, p), R["enlace"](p, p)
        assert R["factores"](g)[2:] == tuple((A+B)*k for k in R["factores"](f)[2:])
        print("Padre", p, "20 cortes", n, "escrituras, 10 enlaces mínimos")
    # El caso en que el camino corto admite un antecesor y el largo queda aislado.
    for k in (0, 1, 15):
        e, n, lista, _, (w, y, z) = controla([(11007, 33279, 28), (33279, 27, 14)], k)
        assert n == 1
        corto, largo = anteriores(z)
        assert corto == y and largo % M == 70683 and anteriores(largo) == (None, None)
        assert recuperar(V(z), 28)[0] == largo and recuperar(V(z), 42) == (w, lista)
        assert recuperar(V(z), 14)[0] == y
        if not k:
            print("Bifurcación, última V", V(z), "orígenes de 14, 28 y 42 pasos", y, largo, w)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    g = arg.add_mutually_exclusive_group()
    g.add_argument("--recuperar", nargs=2, type=int, metavar=("V", "PASOS"))
    g.add_argument("--desde", nargs=2, type=int, metavar=("X", "PASOS"))
    g.add_argument("--padres", nargs="+", type=int)
    g.add_argument("--letras")
    arg.add_argument("--saltos", nargs="+", type=int)
    arg.add_argument("--fila", type=int, default=0)
    a = arg.parse_args()
    if not __debug__:
        arg.error("Ejecutar sin -O para conservar las comprobaciones")
    if a.fila < 0 or (a.fila and not (a.padres or a.letras)):
        arg.error("--fila requiere un índice no negativo y una lista")
    if a.saltos and not a.padres:
        arg.error("--saltos requiere --padres")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        if a.padres:
            if len(a.padres) < 2 or not a.saltos or len(a.saltos) != len(a.padres)-1:
                arg.error("Se necesita una duración por cada par de padres consecutivos")
            muestra(list(zip(a.padres, a.padres[1:], a.saltos)), a.fila)
        elif a.letras:
            muestra(codifica(a.letras), a.fila)
        elif a.recuperar or a.desde:
            inverso = bool(a.recuperar)
            respuesta = recuperar(*a.recuperar) if inverso else hacia_adelante(*a.desde)
            if respuesta is None:
                print("Sin recorrido de esa duración bajo estas reglas")
                return
            x, lista = respuesta
            print("Origen" if inverso else "V final", x if inverso else V(x))
            print("Abierta", lista)
            n, reducida = reducir(lista)
            print("Escrituras", n, "reducida", reducida)
        else:
            verificar()
    except ValueError as err:
        arg.error(str(err))


if __name__ == "__main__":
    main()
