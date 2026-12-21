"""Dos familias que se reúnen con el mismo peso y una fecha de diferencia."""
from argparse import ArgumentParser
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from vecinoForzado import Regla, destino, origen_pedido, longitud, paso

FASE = Path(__file__).resolve().parents[1]


def completar(a, impar, j, veces, w):
    z, p = destino(a, j)
    assert p <= w <= p+veces
    r = 0
    for i in range(veces):
        if (z % 2) != (p < w):
            r += 1 << i
            z += impar*3**p
        p += z % 2
        z = paso(z)
    assert p == w
    b = a+r*(impar << j)
    assert destino(b, j+veces) == (z, w)
    return b, z


def por_bloques(x, k):
    # Recorrido por rachas, independiente de la elección de paridades.
    p = 0
    while k:
        z = x+1 if x % 2 else x
        r = min(k, (z & -z).bit_length()-1)
        assert r > 0
        if x % 2 == 0:
            x >>= r
        else:
            x = 3**r*(z >> r)-1
            p += r
        k -= r
    return x, p


def familia(regla, a, b, j, impar):
    assert impar % 2 == 1 and 0 < a <= impar << j and 0 < b <= impar << j
    i = destino(a, j)[1]
    k = destino(b, j)[1]
    w = max(i, k)
    ext = max(w-i, w-k-1, 0)
    x, u = completar(a, impar, j, ext, w)
    y, v = completar(b, impar, j, ext+1, w)
    bits = regla.palabra(0, v-u)
    n = len(bits)
    assert n <= longitud(v-u)+10
    r = (origen_pedido(bits)-u)*pow(impar*3**w, -1, 2**n) % (2**n)
    l = j+ext+n
    primero = x+(impar*r << (j+ext))
    segundo = y+(impar*r << (j+ext+1))
    valor, peso = destino(primero, l)
    assert (valor, peso) == destino(segundo, l+1)
    ancho = impar << l
    for q in (0, 1, 19):
        z = primero+q*ancho
        t = segundo+2*q*ancho
        assert (z-a) % (impar << j) == (t-b) % (impar << j) == 0
        assert por_bloques(z, l) == por_bloques(t, l+1) == (valor+impar*3**peso*q, peso)
    assert primero <= ancho and segundo <= 2*ancho
    return (j, impar, a, b, i, k, ext, n, l, primero, segundo, peso, valor)


def piloto(op):
    with (FASE/'evidencia/minimos373.csv').open(newline='') as f:
        filas = {int(e['padre']): int(e['origen']) for e in csv.DictReader(f)}
    origenes = [filas[r] for r in (65535, 262143, 327679, 458751, 524287, 287983)]
    origenes.append(1200991791)
    regla = Regla(op.quinto, op.final)
    casos = [(1, 1, 0, 1), (1, 9, 0, 9), (8, 7, 3, 1), (7, 8, 3, 1),
             (1, 65535, 16, 9), (65535, 1, 16, 9), (65535, 65535, 16, 9)]
    casos.extend((a, b, 389, 3**16) for a in origenes for b in origenes)
    with op.destino.open('x', newline='') as f:
        salida = csv.writer(f, lineterminator='\n')
        salida.writerow('j,impar,a,b,wa,wb,extra,hormigas,l,x,y,peso,valor'.split(','))
        for caso in casos:
            salida.writerow(familia(regla, *caso))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--quinto', type=Path, required=True)
    p.add_argument('--final', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    piloto(p.parse_args())
