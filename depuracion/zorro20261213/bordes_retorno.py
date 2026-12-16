"""Cotejos con enumeración literal, mínimos anteriores y dos relojes desiguales."""
import argparse
from collections import Counter
from pathlib import Path

from apoyo_ventanas import apoyo, origen
from control_quince_doble import exigir, huella, valores
from control_retorno import revisar
from retorno_ventanas import visitar


def pequenos():
    n, c = Counter(), Counter()
    for J in (0, 1, 3, 5, 13, 21):
        anteriores = set()
        for k in range(65):
            x, y = valores(k)
            for H in (0, 1, 5, 12):
                for a, lado in ((x, "x"), (y, "y")):
                    b = apoyo(k, H, J, lado, c)
                    exigir(b == (not huella(a, H).isdisjoint(anteriores)), (k, H, J, lado))
                    n["apoyo" if b else "sin"] += 1
            anteriores.update(huella(x, J))
            anteriores.update(huella(y, J))
    exigir(all(c[d] for d in ("directos", "piso", "pequenos", "ensayos")), c)
    print("Literal", dict(n), dict(c), flush=True)


def casos():
    k = 3665
    c = Counter()
    exigir(apoyo(k, 0, 47, "x", c) and c["cinco"] == 1, c)
    x, _ = valores(k)
    # Los seis residuos coprimos módulo 9 y las dos fronteras de la regla corta.
    for m in (1, 2, 4, 5, 7, 8, 703):
        previo = (32*m-2)//9
        for l in (previo, previo+1):
            for j in (4, 5):
                datos = Counter()
                b = origen(l, m, j, datos)
                exigir(datos["cinco"] == int(32*m < 9*l+2 and j >= 5), (m, l, j))
                z = [a for r in range(l) for a in valores(r)]
                visto = m in z
                for _ in range(j):
                    z = [(3*a+1)//2 if a % 2 else a//2 for a in z]
                    visto |= m in z
                exigir(b == visto, (m, l, j, b, visto))
    exigir(x == 32987 and x in huella(703, 42), k)
    exigir(any(703 in huella(9*l+2, 5) for l in range(k)), k)
    print("Cinco", k, c["cinco"], flush=True)
    k = 604731407530069+(885 << 128)
    for j in (48, 49):
        datos = Counter()
        exigir(apoyo(k, 25, j, "ambos", datos) == (j == 49), (k, j, datos))
        print("Dos relojes", 25, j, dict(datos), flush=True)


def seis(archivo):
    grupos = {}
    for fila in archivo.read_text().splitlines():
        k, m, restante = map(int, fila.split())
        grupos.setdefault(k, {})[m] = restante
    exigir(len(grupos) == 6 and sum(map(len, grupos.values())) == 891, archivo)
    for k, raices in grupos.items():
        H = (k.bit_length()-1)*6//5
        c, a = visitar(k, H, raices)
        n, p, b = revisar(k, H, raices)
        exigir((c["amplia"], c["peso"], a) == (n, p, b) and not a, k)
        print("Anteriores", k, H, len(raices), n, p, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raices", type=Path)
    args = parser.parse_args()
    pequenos()
    casos()
    seis(args.raices)
