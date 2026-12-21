"""Codex B. Factoriza por la fecha única del mínimo. No lleva el mínimo en el estado."""
from collections import Counter
from sys import argv


def tramos(k):
    # La parte final nunca baja de su origen. En el tramo inicial
    # leído al revés todo producto debe ser menor que uno.
    sube, baja = {0: 1}, {0: 1}
    finales, inicios = [1], [{0: 1}]
    for j in range(1, k+1):
        m = (1 << j)
        s = {i: sube.get(i-1, 0)+sube.get(i, 0)
             for i in range(j+1) if 3**i > m}
        b = {i: baja.get(i-1, 0)+baja.get(i, 0)
             for i in range(j+1) if 3**i < m}
        finales.append(sum(s.values()))
        inicios.append({i: baja[i-1] for i in b if baja.get(i-1, 0)})
        sube, baja = s, b
    return finales, inicios


def directo(j):
    # En enteros físicos impares menores que 2^j, incluso tras llegar a 1.
    visto = Counter()
    for x in range(1, 1 << j, 2):
        z, w, p, i, g = x, 0, 0, 0, 1 << j
        for t in range(1, j+1):
            w += z & 1
            z = z//2 if z%2 == 0 else (3*z+1)//2
            v = 3**w << (j-t)
            if v < g:
                p, i, g = w, t, v
        visto[i, p] += 1
    return visto


def vuelta(k):
    assert 1 <= k <= 96
    f, a = tramos(k)
    for j in range(1, k+1):
        c = {(i, p): n*f[j-i] for i in range(j+1) for p, n in a[i].items() if f[j-i]}
        assert sum(c.values()) == 2**(j-1)
        if j <= 16:
            assert c == directo(j)
        for (i, p), n in sorted(c.items()):
            print(j, i, p, n, 3**p * 2**(j-i))


if __name__ == "__main__":
    assert __debug__
    vuelta(int(argv[1]))
