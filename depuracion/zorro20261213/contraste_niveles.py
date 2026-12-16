"""Contraste por bloques y por primera llegada a −1, incluida la rama directa."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from contraste_rachas import UNIDAD, arriba, binomial, bloques


def revisar(lab):
    negativas = [(1, 0, 0)]
    for fila in (lab/'negativas.txt').read_text().splitlines():
        negativas.append(tuple(map(int, fila.split())))
    frecuencia = Counter(r for z, i, r in negativas)
    assert frecuencia[0] == 1 and len(negativas) == 5613
    bajos = [(h, z) for h in range(2, 12) for z, i, r in negativas if r <= h-2]
    # Peso total menos los términos pagados por separado.
    cola = (sum(F(c, 4**r) for r, c in frecuencia.items())+F(1, 2**24))/12
    cola -= sum(F(1, 4**h) for h, z in bajos)
    print('Ramas con h < 12 y resto', len(bajos), cola)
    costes = {l: arriba(binomial(l, 240, 0)) for l in range(4, 13)}
    for p in range(1, 19):
        costes[-p] = arriba(F(81, 4**12)*F(16, 15)**p)
    restos = {(p, h): arriba(F(81*4**16, 4**h)*F(4, 15)**p)
              for p in range(13, 19) for h in range(2, 12) if p+h > 28}
    previos = {n: sum(l) for n, *l in (map(int, r.split()) for r in (lab/'rachas.txt').read_text().splitlines())}
    vistos = set()
    peor = (0, 0)
    for linea in (lab/'niveles.txt').read_text().splitlines():
        a, nivel, antes, resto, total = map(int, linea.split())
        assert a not in vistos and nivel == previos[a]
        vistos.add(a)
        x, p = a, 2
        for _ in range(16):
            p += x % 2
            x = (3*x+1)//2 if x % 2 else x//2
        assert antes == sum(bloques((x+1)*2**h-z, p, h, costes, restos) for h, z in bajos)
        assert resto == arriba(cola*81*4**16*F(4, 15)**p)
        assert total == nivel+antes+resto < 495*UNIDAD//1000
        peor = max(peor, (total, a))
    assert vistos == previos.keys() and len(vistos) == 6800
    print('Contraste por padre, máximo y resto', len(vistos), *peor)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--lab', type=Path, required=True)
    revisar(**vars(parser.parse_args()))
