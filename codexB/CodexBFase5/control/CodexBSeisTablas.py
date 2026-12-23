"""Codex B, R93–94. Las seis tablas y su combinación con 39 y 16.

--padre R muestra el modelo conjunto y el cambio del índice.
--indice T comprueba un índice en ese padre y reduce hasta que las
tres reglas por separado se detienen. --tabla imprime el catálogo.
Sin opciones se verifican las masas, las traslaciones y la reserva.
"""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import re
import runpy
import sys

BASE = Path(__file__).resolve().parents[1]
C = BASE / "control"
R = runpy.run_path(str(C/"CodexBVeintisiete.py"))
A = runpy.run_path(str(C/"CodexBUnionDeFiltros.py"))
U, V, O, pct = (A[k] for k in ("U", "V", "O", "pct"))
G, W, P, M, B, T, columnas, opciones, siguiente, pareja = (
    R[k] for k in ("G", "W", "P", "M", "DOS", "TRES", "COLUMNAS", "opciones", "siguiente", "pareja"))
assert G == A["G"] and B == 2**27 and T == 3**17 and len(W) == 6800
PESOS = tuple(range(11, 17))
H = {i: Counter(G[r][1] for r in W if r % 9 == i) for i in columnas}
assert all(h == H[0] and sum(h.values()) == 1360 for h in H.values())
FILAS = {p: tuple(len(opciones(p, i)) for i in columnas) for p in PESOS}
D = {p: Q(1360*sum(FILAS[p]), B) for p in PESOS}
MEDIA = sum(D[p]*H[0][p] for p in PESOS)/1360
assert len(set(D.values())) == 6


@lru_cache(None)
def cuenta(r):
    """39 o 16, cruce de peso 18, coincidencia, adicional y unión."""
    _, corta, comun, *_, antigua = A["cuenta"](r)
    entrada = O["I"][r % 9]
    sola = D[G[r][1]]
    repetida = sola*(entrada+corta-comun)
    nueva = sola-repetida
    assert 0 <= repetida < sola and antigua+nueva < 1
    return antigua, sola, repetida, nueva, antigua+nueva


def grupos(f):
    d = defaultdict(list)
    for r in sorted(W):
        d[f(r), G[r][1]].append(r)
    return {r: lista[0] for lista in d.values() for r in lista}


RED = grupos(lambda r: U["MODELO"][r])
TRES = grupos(A["pareja"])
UNION = grupos(A["conjunto"])


def cambio(r, s, f):
    """Extiende el ajuste anterior si antes se necesitaban menos de 27 bits."""
    g, p = G[r]
    z, w = G[s]
    assert p == w
    b, h = U["corte"](s)
    assert (b, h) == U["corte"](r)
    u = (g-z)*pow(3, -p-2, B) % B
    d = f(r, s)
    m = U["periodo"](s)
    assert m == (1 << b)*3**h and (d-u) % (1 << min(27, b)) == 0
    t = d
    if b < 27:
        t += m*((u-d)//(1 << b)*pow(3, -h, 1 << (27-b)) % (1 << (27-b)))
    assert 0 <= t < (1 << max(27, b))*3**h and t % m == d
    assert (g-z-3**(2+p)*t) % B == 0
    return t


def fila(r):
    s = UNION[r]
    return r, G[r][1], RED[r], TRES[r], s, cambio(r, s, A["cambio"]), cuenta(r)[-1]


def veredictos(y):
    return (U["busca"](y) is not None,
            V["cubre"](V["mascara"](V["tipo"](y)), y//9),
            siguiente(y) is not None)


def reduce(y, mostrar=False):
    """Devuelve un viajero que las tres reglas por separado conservan."""
    viejo = R["VIEJA"]
    while True:
        x = viejo["reduce"](y, True)
        if x < y and mostrar:
            print("Por 39 y 16", R["ficha"](y), "→", R["ficha"](x))
        z = siguiente(x)
        if z is None:
            assert not any(veredictos(x))
            return x
        assert 0 < z < x <= y and z % M in W
        if mostrar:
            print("Por el cruce de peso 18", R["ficha"](x), "→", R["ficha"](z))
        y = z


def mascara():
    """Reconstrucción de la máscara de 72 restos sin leer su valor como dato."""
    J = runpy.run_path(str(C/"CodexBParejas.py"))
    F = runpy.run_path(str(C/"CodexBGeneraCita.py"))
    excluidos = set()
    for j in range(11):
        lector = F["arbol"](j)
        for g, p in G.values():
            datos = F["hojas"](lector, g)
            if datos is not None:
                r, w = datos
                assert p-w >= 4
                x = r+(9 << j)*(g//3**(2+w))
                excluidos.add(x % 243)
    quedan = [a for a in range(243) if a % 9 in columnas and a not in excluidos and
              all((3*a+1-z) % 729 for z in J["RESTOS"])]
    archivo = (BASE/"cruces/CodexBSetentaYDos.lean").read_text()
    valor = int(re.search(r"def mascara : ℕ := (\d+)", archivo)[1])
    assert len(quedan) == 72 and sum(1 << x for x in quedan) == valor
    assert all(P(r, R["reserva"](r)) % 243 in quedan for r in W)
    return quedan


def pruebas():
    test = 0
    for r in sorted(W):
        p = G[r][1]
        s = UNION[r]
        assert cuenta(r) == cuenta(s)
        u, _ = pareja(r, 91)
        y = P(r, u)
        assert (siguiente(y) % M, siguiente(P(r, u+B//2))) == (91, None)
        for modelo, ajuste in ((RED, U["cambio"]), (TRES, A["cambio"]), (UNION, A["cambio"])):
            s = modelo[r]
            t = cambio(r, s, ajuste)
            assert (t+cambio(s, r, ajuste)) % B == 0
            for i in (0, u, u+B//2):
                a = veredictos(P(r, i))
                b = veredictos(P(s, i+t))
                if modelo is RED:
                    assert a[::2] == b[::2]
                elif modelo is TRES:
                    assert a == b
                else:
                    assert any(a) == any(b)
                test += 1
        assert p == G[s][1]
    return test


def resumen():
    print("Peso, sufijos por columna", *columnas, "y total de índices entre", B)
    for p in PESOS:
        print(p, *FILAS[p], int(D[p]*B))
    print("Padres por peso en cada columna", *(H[0][p] for p in PESOS))
    f = mascara()
    print("Reservas módulo 243 por columna", *(sum(x % 9 == i for x in f) for i in columnas))
    print("Modelos de la regla nueva", len(D))
    print("Modelos de 39 y seis con respuestas separadas", len(set(RED.values())))
    print("Tres respuestas", len(set(TRES.values())), "una respuesta", len(set(UNION.values())))
    assert len(set(RED.values())) == 55
    assert len(set(TRES.values())) == len({(*A["cuenta"](r)[:2], D[G[r][1]]) for r in W}) == 180
    assert len(set(UNION.values())) == len({cuenta(r)[-1] for r in W}) == 178
    print("Contrastes de traslaciones", pruebas())
    medias = tuple(sum(v)/len(W) for v in zip(*(cuenta(r) for r in sorted(W))))
    assert MEDIA == medias[1]
    for nombre, v in zip(("39 o 16", "Cruce", "Común", "Adicional", "Cualquiera"), medias):
        print(nombre, v, pct(v))
    print("Padres con aumento estricto", sum(cuenta(r)[3] > 0 for r in W))
    print("Condicional entre conservados", pct(medias[3]/(1-medias[0])))
    for r in [27, 91, 111, 639, 327679]:
        print("Padre", r, "anterior, cruce, común, adicional, cualquiera", *map(pct, cuenta(r)))
    for m in (1, 2, 3, 10):
        print("Al menos", m, "cruces", MEDIA**m)
    assert reduce(2065891327) == 1987736991
    print("Ejemplo en el padre 327679")
    reduce(2065891327, True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    g = cli.add_mutually_exclusive_group()
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--padre", type=int)
    cli.add_argument("--indice", type=int)
    a = cli.parse_args()
    if not __debug__:
        cli.error("Se requieren comprobaciones activas")
    if a.indice is not None and (a.padre is None or a.indice < 0):
        cli.error("--indice requiere un padre y un índice no negativo")
    if a.tabla:
        w = csv.writer(sys.stdout, lineterminator="\n")
        w.writerow(("padre", "peso", "dos", "tres", "cualquiera", "suma", "proporcion"))
        w.writerows(fila(r) for r in sorted(W))
    elif a.padre is None:
        resumen()
    elif a.padre in W:
        r, p, dos, tres, s, t, v = fila(a.padre)
        print("Padre", r, "peso", p, "modelo doble", dos, "triple", tres)
        print("Un veredicto", s, "suma al índice", t, "proporción", v, pct(v))
        if a.indice is not None:
            y = P(r, a.indice)
            assert any(veredictos(y)) == any(veredictos(P(s, a.indice+t)))
            print("Descartado por 39, 16 y cruce", *veredictos(y))
            print("Último", R["ficha"](reduce(y, True)))
    else:
        cli.error("El padre debe pertenecer a los 6800")


if __name__ == "__main__":
    main()
