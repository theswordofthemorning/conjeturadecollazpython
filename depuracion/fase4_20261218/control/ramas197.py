"""Control de los primeros relojes por paridades en cada prolongación."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--relojes", type=Path, required=True)
    p.add_argument("--visitas", type=Path, required=True)
    op = p.parse_args()
    with op.relojes.open() as f:
        filas = {int(fila["r"]): [] for fila in DictReader(f)}
    with op.visitas.open() as f:
        for linea in f:
            r, q, z = map(int, linea.split())
            if q <= 5:
                assert q in (4, 5)
                filas[r].append((q, z))
    print("r,minimo,modulo,uno,dos")
    for r, opciones in filas.items():
        minimo, modulo = (394, 9) if min(opciones)[0] == 4 else (397, 81)
        sirven = []
        for t in range(modulo):
            for q, punto in opciones:
                h = minimo-388-q
                w = punto+2**(16+q)*t
                if 3**(h+2) <= 2**(h+q):
                    continue
                for _ in range(h):
                    if w % 3 != 2:
                        break
                    w = (2*w-1)//3
                else:
                    sirven.append(str(t))
                    break
        assert len(sirven) in (1, 2)
        if len(sirven) == 1:
            sirven.append("")
        print(r, minimo, modulo, *sirven, sep=",")


if __name__ == "__main__":
    main()
