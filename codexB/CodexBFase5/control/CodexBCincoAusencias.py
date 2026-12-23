"""Codex B · R150–151. El hueco de q=73 y los cinco padres.

No se simula ningún horizonte. Se comprueban módulos, formas, fases
y la tabla de los 6.800 prefijos. Véase CodexBCincoAusencias.md.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

DIR = Path(__file__).resolve().parent
R = runpy.run_path(str(DIR / "CodexBRelevos.py"))
Q = runpy.run_path(str(DIR / "CodexBQEstados.py"))
W, M, G, T, P, traza = (R[name] for name in ("W", "M", "G", "T", "P", "traza"))
assert __debug__

CHI = {2**j % 27: 2**j % 73 for j in range(18)}


def omision(a, z, L):
    """Residuo del índice que queda excluido. Se exige p=16, K=19."""
    A, p = G[a]
    assert p == 16 and z % 3
    return (pow(2, L, 73)*(z+CHI[z % 27])-27*A)*pow(3, -21, 73) % 73


def completa():
    # Contraste por triples en vez de la recurrencia normalizada.
    tres = {}
    for i, j, k in product(range(18), repeat=3):
        x = 9*2**i + 3*2**j + 2**k
        tres.setdefault(x % 27, set()).add(x % 73)
    assert len(CHI) == len(tres) == 18
    for z, c in CHI.items():
        assert set(range(73))-tres[z] == {-c % 73}
    capas = list(Q["conjuntos"](73, 2))
    assert capas[2] == tres[1] == set(range(72))
    assert capas[3] == set(range(73))
    print("Pares ternario × 73 en S3", sum(map(len, tres.values())), "de", 18*73)
    print("Estados normalizados", list(map(len, capas)), "falta", 72, "en la tercera capa")
    print("Coeficientes de la omisión por residuo módulo 27", sorted(CHI.items()))
    return tres


def main():
    tres = completa()
    pesos = Counter(p for _, p in G.values())
    print("Pesos en los primeros 16 pasos", sorted(pesos.items()))
    print("Umbral común por padre e índice módulo 73", [(p+4, n) for p, n in sorted(pesos.items())])
    print("Padres con peso inicial menor que 16", len(W)-pesos[16])
    print("a T^16(a) c P_a(c) T^16(P_a(c)) / 73")
    for a in sorted(W):
        A, p = G[a]
        if p < 16:
            continue
        c = -A*pow(3, -18, 73) % 73
        b = P(a, c)
        y, w = traza(b, 16)
        assert (y, w) == (A+3**18*c, p) and y % 73 == 0
        print(a, A, c, b, y//73)
        # Contraste exhaustivo de las 18 secciones y las 73 coordenadas.
        for z in range(27*73):
            if z % 3 == 0:
                continue
            for L in range(9):
                j = omision(a, z, L)
                x = 2**L*z-27*(A+3**18*j)
                assert x % 73 not in tres[x % 27]
                assert (j == c) == ((z + CHI[z % 27]) % 73 == 0)
    casos = sorted(a for a in W if (T(a)+CHI[T(a) % 27]) % 73 == 0)
    print("Destinos T(w) omitidos permanentemente en el corte de índice cero", len(casos))
    print("Menor w y destino", casos[0], T(casos[0]))
    for w in (27, casos[0]):
        print("P_65535, w", w, "T(w)", T(w), "índice ausente por L módulo 9",
              [omision(65535, T(w), l) for l in range(9)])
    assert (casos[0], T(casos[0])) == (5887, 8831)
    assert len({omision(65535, 41, l) for l in range(9)}) == 9
    assert all(omision(65535, 8831, l) == 7 for l in range(9))
    assert (M*73*3//2) == 1971*32768


if __name__ == "__main__":
    main()
