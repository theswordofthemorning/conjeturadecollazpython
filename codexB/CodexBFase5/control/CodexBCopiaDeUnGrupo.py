"""Copia una componente finita de las V de 14 y 28 (R58).

Se buscan a lo sumo --tope piezas abiertas hacia delante. Llegar
al tope deja pendiente la consulta. Al encontrar un terminal se
verifican todos los caminos en ambas direcciones, el orden y el
conjunto de aristas, incluidas las largas que se pueden abrir.
"""
import argparse
from pathlib import Path
import runpy
import sys

R = runpy.run_path(str(Path(__file__).with_name("CodexBRedCorta.py")))
M, V = R["M"], R["V"]
catorce = R["R"]
larga = catorce["R"]


def terminal(x, tope):
    if x <= 0 or x % M not in R["ORIGEN"]:
        raise ValueError("Se necesita un viajero de los 6800 padres")
    if tope < 0:
        raise ValueError("El tope debe ser no negativo")
    for i in range(tope+1):
        y = catorce["siguiente14"](x)
        if y is None:
            y = larga["siguiente"](x)
        if y is None:
            return x
        assert x < y
        x = y
    raise ValueError("No se encontró terminal antes de agotar el tope. Caso pendiente.")


def log3(n):
    assert n >= 1
    l = 0
    while n >= 3:
        n //= 3
        l += 1
    return l


def aristas(x):
    """Consulta directa de las dos piezas en la órbita de x."""
    for d in (14, 28):
        v, _, _ = catorce["trazo"](x, d)
        y, rem = divmod(v-1, 3)
        existe = rem == 0 and y % M in R["ORIGEN"]
        if d == 28 and existe:
            existe = catorce["trazo"](x, 16)[0] % 4096 == larga["PUERTA"][y % 9]
        q = (catorce["siguiente14"] if d == 14 else larga["siguiente"])(x)
        assert q == (y if existe else None)
        if existe:
            assert (catorce["anterior14"] if d == 14 else larga["anterior"])(y) == x
            yield d, y


def grupo(z):
    dist = R["componente"](z)
    assert len(dist) == len(set(dist.values()))
    fila = {}
    altura = max(dist.values())//14
    assert altura <= 6*log3(z+1)+5
    for x in sorted(dist):
        d = dist[x]
        assert d % 14 == 0 and x <= z
        y, palabra = R["hacia_adelante"](x, d)
        assert y == z and R["recuperar"](V(z), d) == (x, palabra)
        e = R["enlace"](palabra)
        assert e.b == d
        assert catorce["trazo"](V(x), d)[:2] == (V(z), e.h)
        enlaces = tuple((a, dist[v]) for a, v in aristas(x))
        assert all(a+t == d for a, t in enlaces)
        fila[x] = (d, e.h, x % M, tuple(palabra), enlaces)
    # Además de cada arista presente, comprueba ausencias y la cota de altura.
    for n in range(altura+3):
        v = R["recuperar"](V(z), 14*n)
        if v is None:
            assert 14*n not in dist.values()
        else:
            assert dist[v[0]] == n*14
    for x, (d, p, *_) in fila.items():
        for y, (a, q, *_) in fila.items():
            assert (x < y) == ((3**q << d) < (3**p << a))
    return altura, fila


def copia(x, k, tope=64, muestra=False, h=None):
    if k < 0:
        raise ValueError("La copia debe tener índice no negativo")
    z = terminal(x, tope)
    altura, fila = grupo(z)
    if h is None:
        h = altura
    if h < altura:
        raise ValueError(f"La altura de la componente es {altura}")
    t = (23*(h+2))//2
    w = z+((M << 28)*3**t)*k
    alto, trasladada = grupo(w)
    assert alto == altura and tuple(trasladada.values()) == tuple(fila.values())
    if muestra:
        print(f"Origen {x} · terminal {z} · altura {altura} · miembros {len(fila)}")
        print(f"Copia {k} · terminal {w} · paso del índice 2^28 por 3^{t}")
        print("Orden desde el mínimo, aristas por su duración en T")
    for (y, (d, p, r, _, enlaces)), v in zip(fila.items(), trasladada):
        assert p <= t
        assert v == y+((M << (28+d))*3**(t-p))*k
        if muestra:
            salidas = ",".join(str(a) for a, _ in enlaces) or "fin"
            print(f"  padre {r} · T {d} · peso {p} · {28+d} bits {t-p} tritos · {salidas}")
            print(f"    {y} -> {v}")
    return altura, len(fila)


def controles():
    indices = [(65535, 0), *R["INDICES"]]
    for r, u in indices:
        x = r+M*u
        h, m = copia(x, 1, muestra=True)
        for k in (0, 2, 19, 10**6):
            for a in (h, h+2):
                assert copia(x, k, h=a) == (h, m)
    # Incluye una pieza larga que también se lee como dos cortas.
    r, s = next((r, s) for r in sorted(catorce["EMITE"])
                for s in sorted(R["ORIGEN"]) if catorce["medio"](r, s) is not None)
    x = r+M*larga["enlace"](r, s).u
    assert len(tuple(aristas(x))) == 2
    h, m = copia(x, 3, muestra=True)
    assert h >= 2 and m >= 3
    try:
        terminal(x, 0)
    except ValueError as e:
        assert "pendiente" in str(e)
    else:
        raise AssertionError("El tope cero no permitía llegar al terminal")
    print("Conforme el orden, los padres, las aristas, la fórmula, las ausencias y el tope.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--entero", type=int)
    g.add_argument("--padre", type=int, nargs=2, metavar=("RESTO", "INDICE"))
    p.add_argument("--copia", type=int, default=1)
    p.add_argument("--tope", type=int, default=64)
    p.add_argument("--altura", type=int)
    a = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las verificaciones")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        x = a.entero
        if a.padre is not None:
            r, u = a.padre
            if r not in R["ORIGEN"] or u < 0:
                p.error("Padre desconocido o índice negativo")
            x = r+M*u
        if x is None:
            controles()
        else:
            copia(x, a.copia, a.tope, True, a.altura)
    except ValueError as err:
        p.error(str(err))


if __name__ == "__main__":
    main()
