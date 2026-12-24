"""Control exacto de R493–501. Reconstruye las tablas desde T y su inversa."""
from collections import Counter
from pathlib import Path
import re


def pico(n):
    return 18*n + 8


def traza(x, k):
    w = 0
    for _ in range(k):
        w += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    return x, w


def origenes(z, k):
    pendientes = [(z, 0)]
    for _ in range(k):
        antes = []
        for x, w in pendientes:
            antes.append((2*x, w))
            if x % 3 == 2:
                antes.append(((2*x-1)//3, w+1))
        pendientes = antes
    return [(x//18, w) for x, w in pendientes if x % 18 == 8]


def comunes(n, k):
    a = {w for _, w in origenes(2*pico(n), k)}
    b = {w+1 for _, w in origenes(12*n+5, k)}
    return sorted(a & b)


def tabla(fichero, nombre):
    f = Path(__file__).resolve().parents[1] / "cruces" / ("CodexB"+fichero+".lean")
    fuente = f.read_text(encoding="utf-8").split("def "+nombre+" (")[1].split("\n\n")[0]
    return {int(k) if k != "_" else -1: (int(i), int(j))
            for k, i, j in re.findall(r"\| (\d+|_) => \((\d+),(\d+)\)", fuente)}


def lee(t, n):
    return t[n] if n in t else t[-1]


def hijo(n, c, t):
    q, r = divmod(n, 9)
    return 524288*q + lee(t, r)[c]


def main():
    t = tabla("DieciochoFormulasParaElArbol", "par")
    print("R493–497  indice izq der diferencia")
    for n in range(9):
        i, j = lee(t, n)
        assert n < j < i
        assert (i, 2) in origenes(2*pico(n), 18)
        assert (j, 1) in origenes(12*n+5, 18)
        assert traza(pico(i), 18) == (2*pico(n), 2)
        assert traza(pico(j), 18) == (12*n+5, 1)
        print(n, i, j, i-j)
    print("Raíz 8. Altura, tamaño, fecha, peso, cifras del mayor punto")
    capa = {0}
    vistos = set()
    for k in range(13):
        assert vistos.isdisjoint(capa) and len(capa) == 2**k
        vistos.update(capa)
        for n in capa:
            assert traza(pico(n), 19*k) == (8, 2*k)
            i, j = (hijo(n, c, t) for c in range(2))
            assert traza(pico(i), 18) == (2*pico(n), 2)
            assert traza(pico(j), 18) == (12*n+5, 1)
        print(k, len(capa), 19*k, 2*k, len(str(pico(max(capa)))))
        capa = {hijo(n, c, t) for n in capa for c in range(2)}

    u = tabla("DiecinueveEsElPrimerRelojComun", "pruebas")
    print("R498–499  fecha, dos índices, pesos de ambos lados en cada índice")
    for k in range(18):
        i, j = lee(u, k)
        a, b = comunes(i, k), comunes(j, k)
        assert set(a).isdisjoint(b)
        print(k+1, i, j, a, b)
    v = tabla("DosOrigenesParaCadaUnidad", "dupla")
    hist = Counter()
    for r in range(81):
        if r % 3 == 0:
            continue
        opciones = sorted(i for i, w in origenes(r, 19) if w == 2)
        hist[len(opciones)] += 1
        i, j = lee(v, r)
        assert (i, j) == (opciones[0], opciones[-1]) and i < j
        for q in (0, 1, 10**100 + r):
            z = r + 81*q
            for a in (i, j):
                x = pico(a + 262144*q)
                assert traza(x, 19) == (z, 2) and 9*x < 2**19*z
    assert sum(hist.values()) == 54 and min(hist) >= 2
    print("R500–501  número de orígenes con 2 impares -> unidades módulo 81")
    print(dict(sorted(hist.items())))
    print("Dos orígenes verificados para cada uno de los 54 restos y tres cocientes.")


if __name__ == "__main__":
    main()
