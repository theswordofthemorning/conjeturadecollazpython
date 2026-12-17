"""Contraste finito por todas las ramas, contando pares hasta la primera visita a 1."""
import argparse
from collections import Counter
from functools import lru_cache

from control_persistencia import fin
from control_regreso_total import exigir, paso
from control_terceros import bajar


@lru_cache(maxsize=100000)
def cuenta(x):
    pares = 0
    for i in range(1025):
        if x == 1:
            return pares, i
        pares += int(x % 2 == 0)
        x = paso(x)
    raise ArithmeticError(x)


def medir(limite):
    c = Counter()
    for x in range(1, limite+1):
        e, j = cuenta(x)
        c["max_pasos"] = max(c["max_pasos"], j)
        for s, palabra in bajar(x):
            d, _ = cuenta(s)
            exigir(d <= e, (x, s, e, d))
            c["caminos"] += 1
            c["verticales"] += int("V" in palabra)
            if s != 1:
                exigir(e-d == len(palabra)-palabra.count("R"), (x, s, palabra))
            if s == x and s != 1:
                c["fuentes"] += 1
                n, resto = divmod(fin(s)-27, 36)
                exigir(n >= 0 and resto == 0, s)
                vistos = set()
                for t, ruta in bajar(18*n+13):
                    f, _ = cuenta(t)
                    exigir(f < d, (s, t))
                    if t != 1:
                        exigir(d-f == 1+len(ruta)-ruta.count("R"), (s, t, ruta))
                    vistos.add(t)
                c["destinos"] += len(vistos)
                c["multiples"] += int(len(vistos) > 1)
    print(limite, sorted(c.items()))


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("limite", type=int)
    medir(analizador.parse_args().limite)
