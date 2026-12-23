"""Codex B · Las primeras fechas de cada grupo de cobertura.

Prueba de los dos prefijos y dos recorridos enteros independientes.
Por defecto usa 5 GiB libres y g++. --rapido reduce a Q=13.
Requiere las clases W del laboratorio y los dos motores en esta carpeta.
"""
import argparse
from collections import Counter
from io import StringIO
from math import comb
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

DIR = Path(__file__).resolve().parent
BASE = runpy.run_path(str(DIR / "CodexBPlazosDeCopias.py"))
W, G, compila, testigo = (BASE[k] for k in ("W", "G", "compila", "testigo"))
RES = {w % 9 for w in W}
assert __debug__ and RES == {0, 1, 3, 6, 7}
COTAS = {2: (16000, 29000, 50000, 85000, 145000, 250000),
         3: (1400, 2050, 2900, 4200, 6400, 9000),
         4: (470, 610, 790, 1040, 1350, 1800)}


def lee(informe, contraste):
    lineas = StringIO(informe)
    filas = StringIO(contraste)
    datos = {}
    for linea in lineas:
        q, r, cota, alto, n = map(int, linea.split())
        puntos = dict(tuple(map(int, next(lineas).split())) for _ in range(n))
        assert n == len(puntos)
        C = 3**(q+r-1)
        assert all(0 <= s < C and alto-48 < h <= alto for s, h in puntos.items())
        assert max(puntos.values()) == alto <= cota
        assert list(map(int, next(filas).split())) == [q, r, alto, C, n, comb(alto-1, r-1)]
        datos[q, r] = alto, puntos
    assert not filas.read()
    return datos


def recuento(rapido):
    casos = [(q, r) for q in range(13, 14 if rapido else 19) for r in (2, 3, 4)]
    entrada = "".join(f"{q} {r} {COTAS[r][q-13]}\n" for q, r in casos)
    with TemporaryDirectory(prefix="CodexB-Calendarios-") as tmp:
        a = compila(tmp, "PosicionesTardias")
        b = compila(tmp, "ContrasteDePosiciones")
        f = subprocess.run([a], input=entrada, text=True, stdout=subprocess.PIPE, check=True)
        g = subprocess.run([b], input=f.stdout, text=True, stdout=subprocess.PIPE, check=True)
    datos = lee(f.stdout, g.stdout)
    assert list(datos) == casos
    return datos


def admitida(r, L, A, s):
    U = (pow(4, -s, 27)-1)//3
    return (U+3**(r-1)*A*pow(2, 1-L, 9)) % 9 in RES


def fecha_viajeros(q, r, alto, puntos):
    """T(w) para todo w y todo origen con peso inicial q-2."""
    # Para plazos inferiores, cada clase de s mod 9 ya falla en algún punto.
    suelo = alto-48
    assert {s % 9 for s in puntos} == set(range(9))
    representantes = {}
    for a in sorted(W):
        A, p = G[a]
        if p+2 == q:
            representantes.setdefault(A % 9, a)
    def fallo(L):
        for A in representantes:
            for s, c in puntos.items():
                if c > L and admitida(r, L, A, s):
                    return representantes[A], s
        return None
    L = next(L for L in range(suelo+1, alto+1) if fallo(L) is None)
    assert all(fallo(l) is not None for l in range(suelo, L))
    a, s = fallo(L-1)
    C = 3**(q+r-1)
    U = (pow(4, -s, 3*C)-1)//3
    # Reconstrucción del caso de imposibilidad a una fecha menos.
    w = (U+3**(r-1)*G[a][0]*pow(2, 2-L, C)) % C
    y = min(x for x in W if x % 9 == w % 9)
    i = (w-y)//9*pow(65536, -1, C//9) % (C//9)
    assert (y+589824*i) % C == w
    if r >= 3:
        assert testigo(q, r, L, s, U) == (a, y, i)
    return L, s, a, y, i


def dos_prefijos(q, r, alto, puntos, L):
    """Para cada déficit m≥1 se prueban 0..m-1 y 1..m.

    Las dos listas son conjuntos de valores de Y módulo N, NO meras
    cardinalidades. Su intersección debe ser vacía en cada paridad.
    """
    N = 3**(q+r)
    maximo = q-2
    assert L-maximo-2 >= alto-48
    comparaciones = ausencias = 0
    for delta in (0, 1):
        final = pow(2, L-1-delta, N)
        casos = [(final*pow(4, -s, N) % N, c+delta) for s, c in puntos.items()]
        for m in range(1, maximo+1):
            b = 3**r*(3**m-2**m)
            fallos_1 = {(v+b) % N for v, c in casos if c+m > L}
            fallos_2 = {(v+2*b) % N for v, c in casos if c+m+1 > L}
            assert fallos_1.isdisjoint(fallos_2)
            comparaciones += 1
            ausencias += len(fallos_1)
    return comparaciones, ausencias


def tabla(datos):
    print("Q p padres ejemplo r peso N_todos N_Tw coste_max tardías formas contraste grupos fallos_1 s a_origen padre_w t_w")
    for q in sorted({q for q, _ in datos}):
        C = 3**q
        datos[q, 1] = 2*C-1, {s: 1+2*s for s in range(C-24, C)}
        grupo = [x for x in W if G[x][1] == q-2]
        for r in (1, 2, 3, 4):
            alto, puntos = datos[q, r]
            L, s, a, y, i = fecha_viajeros(q, r, alto, puntos)
            pares1, f1 = dos_prefijos(q, r, alto, puntos, L)
            pares2, f2 = dos_prefijos(q, r, alto, puntos, alto+1)
            # Con p=q-2 y m=0 el plazo para todos los positivos es alto+1.
            # El plazo en la columna T(w) es el menor común del grupo.
            print(q, q-2, len(grupo), min(grupo), r, q-2+r, 17+alto, 16+L,
                  alto, len(puntos), comb(alto-1, r-1), 3**(q+r-1),
                  pares1+pares2, f1+f2, s, a, y, i)
    assert Counter(p for _, p in G.values()) == {11: 2625, 12: 2465, 13: 1250,
                                                  14: 385, 15: 70, 16: 5}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rapido", action="store_true")
    args = p.parse_args()
    tabla(recuento(args.rapido))


if __name__ == "__main__":
    main()
