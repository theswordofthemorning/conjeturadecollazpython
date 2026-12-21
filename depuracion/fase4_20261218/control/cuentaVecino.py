"""Propagación en sentido directo y control afín de las aristas usadas."""
from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader
from math import gcd
from pathlib import Path


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def leer(ruta):
    filas = []
    for linea in ruta.read_text(encoding="utf-8").splitlines():
        if linea.startswith("  ⟨"):
            filas.append(tuple(int(a) for a in linea.split("⟨")[1].split("⟩")[0].split(",")))
    assert filas[:3] == [(1, 1, 0, 0, 0), (1, 1, 0, 1, 1), (1, 3, -2, 3, 2)]
    for p, q, d, par, impar in filas:
        assert p > 0 and q > 0 and p % 2 == q % 2 == 1 and gcd(p, q) == 1
        for bit, hijo in enumerate((par, impar)):
            if hijo == 0:
                continue
            # Dos puntos en cada recta, misma paridad en cada coordenada.
            u, v, b, _, _ = filas[hijo]
            x = 2*abs(d)+4+bit
            while (p*x+d) % q:
                x += 2
            for a in (x, x+2*q):
                y = (p*a+d)//q
                assert v*paso(y) == u*paso(a)+b
    return filas


def directo(w, r, fecha, corte, filas, usar):
    nivel = {(w, r, False, 2 if usar and w == 16 else 0): 1}
    for k in range(16, fecha):
        sigue = defaultdict(int)
        for (peso, resto, pedir, nodo), n in nivel.items():
            espera = pedir or 7863*(peso-1) <= 4961*k
            para, impara = filas[nodo][3:] if k < corte else (0, 0)
            if impara != 1:
                sigue[peso+1, 2, resto == 2 and espera, impara] += n
            if para != 1 and 7863*peso > 4961*(k+1) and not (resto == 1 and espera):
                sigue[peso, 3-resto, resto == 2 and espera, para] += n
        nivel = sigue
    return sum(nivel.values())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--corte", type=int, required=True)
    parser.add_argument("--fecha", type=int, required=True)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--firmas", type=Path, required=True)
    op = parser.parse_args()
    filas = leer(op.tabla)
    with op.firmas.open() as datos:
        original = {(int(r["peso16"]), int(r["resto3"])): int(r["conservadas"])
                    for r in DictReader(datos)}
    assert len(original) == 11
    print("peso16,resto3,con_signo,con_vecino,ganadas,total")
    for w in range(17):
        for r in (1, 2):
            antes = directo(w, r, op.fecha, op.corte, filas, False)
            if (w, r) in original:
                assert original[w, r] == antes
            quedan = antes if w < 16 else directo(w, r, op.fecha, op.corte, filas, True)
            assert 10**12 * quedan < 499629 * 2**(op.fecha-16)
            print(w, r, antes, quedan, antes-quedan, 2**(op.fecha-16), sep=",")


if __name__ == "__main__":
    main()
