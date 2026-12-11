"""Clasifica las continuaciones por todos los posibles alumnos de igual reloj y peso."""
import argparse


def numeradores(palabras):
    unos = set()
    ciclos = {}
    for s, b in palabras:
        p = 3**s
        unos.add(p-b)
        for v in (5, 7, 10):
            n = p*v-b
            opcion = s, v != 5
            if n not in ciclos or ciclos[n] < opcion:
                ciclos[n] = opcion
    return unos, ciclos


def censar(hasta):
    palabras = [(0,0)]
    for k in range(1,hasta+1):
        palabras = [hijo for s,b in palabras for hijo in ((s,b),(s+1,3*b+2**(k-1)))]
        unos, ciclos = numeradores(palabras)
        cercanas = lejanas = 0
        for s, b in palabras:
            n = 5*3**s-b
            l, otro = ciclos[n]
            if l > s or (l == s and otro):
                cercanas += 1
            elif n in unos:
                lejanas += 1
        print(f"k={k} clases={2**k} ciclo de cinco={cercanas} "
              f"sólo raíz uno={lejanas} sin alumno={2**k-cercanas-lejanas}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True)
    a = p.parse_args()
    if a.hasta < 1:
        p.error("Se requiere un horizonte positivo.")
    censar(a.hasta)
