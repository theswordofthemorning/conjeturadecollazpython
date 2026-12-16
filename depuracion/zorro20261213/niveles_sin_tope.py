"""Coste conjunto uniforme para todo tramo finito de niveles a la derecha."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

from cola_tres import cola
from rachas_sin_tope import negativas
from visitas_tres import leer, PASO

UNIDAD = 10**12


def arriba(x):
    return -(-x*UNIDAD//1)


def invertir(u, p, h, costes):
    pila = [(u, p, h)]
    total = 0
    while pila:
        x, f, j = pila.pop()
        # No se presume que valga la exclusión de los niveles 0 y 1.
        if (1 << j)*3**f <= PASO:
            return UNIDAD
        if f == 0:
            total += costes[j-16]
        elif x % 3 == 0:
            continue
        elif j+f == 28:
            total += costes[-f]
        else:
            assert j+f < 28
            pila.append((2*x, f, j+1))
            if x % 3 == 2:
                pila.append(((2*x-1)//3, f-1, j+1))
    return total


def medir(ruta, anterior, salida):
    costes = {l: arriba(cola(l, 240, 0)) for l in range(4, 13)}
    for p in range(1, 19):
        costes[-p] = arriba(F(81, 4**12)*F(16, 15)**p)
    datos = [(1, 0, 0), *negativas(24)]
    pagos = [(z, r+k) for z, i, r in datos for k in range(2, 12-r)]
    assert len(pagos) == len(set(pagos))
    print('Términos por h=r+k', sorted(Counter(h for z, h in pagos).items()))
    resto = sum(F(4, 3*4**max(12, r+2)) for z, i, r in datos)+F(1, 12*2**24)
    print('Peso del resto', resto)
    altos = {p: arriba(PASO**2*F(4, 15)**p*resto) for p in range(13, 19)}
    cortos = {(p, h): arriba(F(PASO**2, 4**h)*F(4, 15)**p)
              for p in range(13, 19) for h in range(2, 12) if p+h > 28}
    previos = {n: sum(l) for n, *l in (map(int, r.split()) for r in anterior.read_text().splitlines())}
    peor = (0, 0)
    padres = leer(ruta)
    assert padres.keys() == previos.keys()
    with salida.open('w', encoding='utf8') as f:
        for n, (x, p, _) in sorted(padres.items()):
            assert 13 <= p <= 18
            bajo = sum(invertir(((x+1) << h)-z, p, h, costes) if h+p <= 28
                       else cortos[p, h] for z, h in pagos)
            total = previos[n]+bajo+altos[p]
            print(n, previos[n], bajo, altos[p], total, file=f)
            peor = max(peor, (total, n))
    print('Padres, mayor cota por billón y resto', len(padres), *peor)
    print('SHA-256', sha256(salida.read_bytes()).hexdigest())


if __name__ == '__main__':
    opciones = ArgumentParser()
    for clave in ('ruta', 'anterior', 'salida'):
        opciones.add_argument('--'+clave, type=Path, required=True)
    medir(**vars(opciones.parse_args()))
