"""Codex B. Mínimo exacto de la pendiente, vía avance de las palabras."""
from collections import defaultdict
from sys import argv


def marcha(k):
    assert 1 <= k <= 96
    estados = {(1, 0, 0): 1}
    for j in range(1, k+1):
        if j > 1:
            tabla = defaultdict(int)
            for (w, i, p), n in estados.items():
                for v in (w, w+1):
                    if (3**v << i) < (3**p << j):
                        tabla[v, j, v] += n
                    else:
                        tabla[v, i, p] += n
            estados = tabla
        assert sum(estados.values()) == 1 << (j-1)
        datos = defaultdict(int)
        for (w, i, p), n in estados.items():
            datos[i, p] += n
        for (i, p), n in sorted(datos.items()):
            print(j, i, p, n, 3**p << (j-i))


if __name__ == "__main__":
    assert __debug__
    marcha(int(argv[1]))
