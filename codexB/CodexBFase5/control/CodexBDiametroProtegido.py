"""Codex B. R95–96. Rutas que permanecen entre los mínimos de 39 y 16.

--lista R S ... inserta el 639 sólo donde hace falta.
--por639 lo intercala entre todos.
--fila N elige una copia de la subfamilia de partida.
--par R S explica el paso directo o devuelve un testigo del obstáculo.
--tabla imprime el grado de bloqueo y la entrada de cada padre.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from pathlib import Path
import runpy
import sys

C = Path(__file__).resolve().parent
D = runpy.run_path(str(C/"CodexBSeisTablas.py"))
A, U, V, O, R, W, M, G, P, columnas = (D[k] for k in
    ("A", "U", "V", "O", "R", "W", "M", "G", "P", "columnas"))
VIEJA = R["VIEJA"]
UVES = VIEJA["RED"]["R"]
H = 639
# Se fija exactamente un sufijo por peso y columna.
TABLA = {
    11: (303, 1823, 235, 927, 297),
    12: (683, 1223, 25, 583, 59),
    13: (2, 28, 74, 385, 179),
    14: (8, 1459, 917, 1154, 532),
    15: (32, 280, 725, 1416, 1621),
    16: (128, 908, 168, 208, 853),
}
TIPOS = sorted(V["REP"])


def bloqueo(r):
    g, p = G[r]
    if p == 11:
        if g % 9 in (4, 7):
            return 4
        if g % 27 in (5, 11, 14, 20):
            return 3
        if g % 81 in (8, 17, 62, 71):
            return 2
        if g % 81 in (10, 19, 37, 46, 73):
            return 1
    return 0


def entrada(s):
    return min(4, V["racha"](s)-2) if s % 9 == 6 else 4


def directo(r, s):
    return bloqueo(r) <= entrada(s)


def sufijo(r, s):
    assert directo(r, s)
    return TABLA[G[r][1]][columnas.index(s % 9)]


def aislado(y):
    return (UVES["anterior14"](y) is None and UVES["R"]["anterior"](y) is None
            and UVES["siguiente14"](y) is None and UVES["R"]["siguiente"](y) is None)


def protegido(y):
    return aislado(y) and not VIEJA["vecinos"](y)


def ruta(padres, todos=False, h=H):
    assert padres and set(padres) <= W and entrada(h) == 4 and bloqueo(h) == 0
    lista = [padres[0]]
    for r, s in zip(padres, padres[1:]):
        if todos or not directo(r, s):
            lista.append(h)
        lista.append(s)
    return lista


def ejemplo(padres, todos=False, n=0, h=H, mostrar=True):
    lista = ruta(padres, todos, h)
    m = len(lista)-1
    b = R["reserva"](lista[0])
    a, d, v, e = R["regla"](lista, 3, b, sufijo=sufijo, bits_final=12)
    assert d == (1 << (27*m+12))*27 and e == (1 << 12)*3**(17*m+3)
    y = P(lista[0], a+d*n)
    primero = y
    if mostrar:
        print("Índice de partida", a, "+", d, "· n")
        print("Índice de llegada", v, "+", e, "· n")
        print("Copia", n, "cruces", m, "intercalados", len(lista)-len(padres))
    for j, p in enumerate(lista):
        if j:
            y = R["siguiente"](y)
        assert y % M == p and protegido(y)
        if mostrar:
            print(j, R["ficha"](y), "aislado en 39 y mínimo en 16")
    assert y == P(lista[-1], v+e*n) and R["siguiente"](y) is None
    assert R["traza"](primero, 27*m+1)[0] == R["T"](y)
    if mostrar:
        print("Reunión en fechas", 27*m+1, "y 1, valor", R["T"](y))
        print("Parada exacta de las tres reglas")
    return primero, y


def explica(r, s):
    print("Bloqueo", bloqueo(r), "entrada", entrada(s))
    if directo(r, s):
        print("Directo con sufijo", sufijo(r, s))
    else:
        assert G[r][1] == 11 and s % 9 == 6 and R["opciones"](11, 6) == (927,)
        u, v = R["pareja"](r, s, 927)
        z = P(s, v)
        p = VIEJA["vecinos"](z)[0]
        assert p.origen.h <= 17
        print("El único sufijo 927 conduce a", R["ficha"](z), "desde", R["ficha"](P(r, u)))
        print("Las llegadas de índice", v, "+ 3^17 · n tienen vecino menor a 16")
        print("Subfamilia", VIEJA["descripcion"](p.origen), "con fecha", p.fecha)
        print("Vecino", VIEJA["descripcion"](p.menor), "con fecha 16")
        print("Se puede pasar por", H)


@lru_cache(None)
def prefijos(i):
    entradas = O["UC"][i][0]
    # Se trabaja en el sello / 27. Si hay una llegada antigua
    # a cualquier altura de esta subfamilia, su proyección
    # a los primeros 17 tritos también tiene que coincidir.
    return frozenset((min(17, h), z % 3**min(17, h)) for h, z in entradas)


def comprueba():
    assert V["tipo"](H) == (0, 6) and G[H][1] == 13
    assert len(TIPOS) == 20 and all(V["tipo"](r) == a for a, r in V["REP"].items())
    assert R["opciones"](11, 6) == (927,)
    # En cada columna, el destino módulo 3^19 sólo depende
    # de r, q y el primer ajuste, pues X crece en M por 3^17.
    controles, bloqueados = 0, 0
    for r in sorted(W):
        g, p = G[r]
        for i in columnas:
            q = TABLA[p][columnas.index(i)]
            assert q in R["opciones"](p, i)
            a = (q-g)*pow(3, -p-2, 2048) % 2048
            x, rem = divmod(R["traza"](g+3**(p+2)*a, 11)[0]-1, 3)
            assert rem == 0 and x % 9 == i
            assert all((h, O["sello"](x) % 3**h) not in prefijos(i) for h in range(18))
            for t in TIPOS:
                if t[0] != i:
                    continue
                s = V["REP"][t]
                malo = V["cubre"](V["mascara"](t), x//9)
                assert malo == (not directo(r, s))
                u, v = R["pareja"](r, s, q)
                z = P(s, v)
                assert (x-z) % 3**19 == 0 and P(r, u) > z
                vs = VIEJA["vecinos"](z)
                assert bool(vs) == malo and not any(UVES["anteriores"](z))
                if malo:
                    assert p == 11 and i == 6 and vs[0].origen.h <= 17
                    bloqueados += V["CUENTA"][t]
                controles += 1
    return controles, bloqueados


def resumen():
    controles, bloqueados = comprueba()
    b = Counter(map(bloqueo, W))
    c = Counter(map(entrada, W))
    filas = Counter((bloqueo(r), entrada(r)) for r in W)
    print("Contrastes de padre y tipo de destino", controles)
    print("Sufijos por peso y columna", *columnas)
    for p, e in TABLA.items():
        print(p, *e)
    print("Filas por bloqueo y columnas por entrada, de 0 a 4")
    for j in range(5):
        print(*(filas[j, k] for k in range(5)), "total", b[j])
    print("Totales", *(c[k] for k in range(5)))
    malas = sum(b[j]*c[k] for j in b for k in c if j > k)
    assert controles == 6800*20 and malas == bloqueados == 1480930
    print("Pasos directos entre protegidos", len(W)**2-malas, "rodeos necesarios", malas)
    print("Padres que pueden servir de intermedio universal", filas[0, 4])
    assert filas[0, 4] == 4098 and not directo(91, 2715)
    explica(91, 2715)
    ejemplo([91, 2715])
    for r in sorted(W):
        ejemplo([r, r], True, 2, mostrar=False)
    print("Ida y vuelta por el padre 639 para los", len(W), "padres, correcto")
    patron = [min(r for r in W if (bloqueo(r), entrada(r)) == a) for a in sorted(filas)]
    for todos in (True, False):
        ejemplo(patron+patron[::-1], todos, 11, mostrar=False)
    print("Contrastes de listas con todos los tipos de padre, correctos")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    grupo = cli.add_mutually_exclusive_group()
    grupo.add_argument("--lista", type=int, nargs="+")
    grupo.add_argument("--par", type=int, nargs=2)
    grupo.add_argument("--tabla", action="store_true")
    cli.add_argument("--por639", action="store_true")
    cli.add_argument("--fila", type=int, default=0)
    a = cli.parse_args()
    if not __debug__:
        cli.error("Se requieren comprobaciones activas")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if not set(a.lista or a.par or []) <= W:
        cli.error("Todos los padres deben pertenecer a los 6800")
    if a.fila < 0 or ((a.fila or a.por639) and not a.lista):
        cli.error("Se necesita una lista para escoger una fila no negativa o pedir el rodeo")
    if a.lista:
        ejemplo(a.lista, a.por639, a.fila)
    elif a.par:
        explica(*a.par)
    elif a.tabla:
        w = csv.writer(sys.stdout, lineterminator="\n")
        w.writerow(("padre", "bloqueo", "entrada", "intermedio_universal"))
        w.writerows((r, bloqueo(r), entrada(r), int(bloqueo(r) == 0 and entrada(r) == 4))
                    for r in sorted(W))
    else:
        resumen()


if __name__ == "__main__":
    main()
