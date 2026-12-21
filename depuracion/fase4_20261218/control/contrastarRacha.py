"""Revisar las continuaciones de las dos familias por visita inversa."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, es_entrada
from potenciasVisita import camino


def mejor(z, diferencia, k):
    if diferencia < 0:
        return True
    if diferencia >= k*2902 or z % 3 == 0:
        return False
    if z % 3 == 2 and mejor((2*z-1)//3, diferencia-2902, k-1):
        return True
    return mejor(z*2, diferencia+4961, k)


def continua(x):
    ruta, _ = camino(x, 392)
    w = sum(z & 1 for z in ruta[:16])
    prohibidos = [0] if es_entrada(x % 65536) else []
    for j, z in enumerate(ruta[16:], 16):
        k = min(13, max(10, w-58))
        d = 7863*w-4961*j
        if d <= 0 or mejor(z, d, k):
            return False
        if j == 392:
            return True
        if d <= 7863:
            prohibidos.append(0)
        b = z & 1
        if 0 in prohibidos and 1 in prohibidos:
            return False
        if z % 3 == 1:
            if b in prohibidos:
                return False
            prohibidos.clear()
        if b:
            if mejor(3*z+1, d+7863, k+1):
                return False
            if mejor(z//2, d-4961, k):
                prohibidos.append(0)
            if mejor(3*z+2, d+7863, k+1):
                prohibidos.append(1)
            if 0 in prohibidos and 1 in prohibidos:
                return False
        w += b
    raise AssertionError


def verificar(op):
    saldos = leer(op.saldos)
    anteriores = {(a['padre'], a['nivel']): a for a in leer(op.columnas) if a['fijos'] == 0}
    for r, x in [(248511, 142411890281151), (423151, 652644807919)]:
        assert x % 589824 == r
        mascara = sum(2**i for i in range(8) if continua(x+(i << 389)))
        assert mascara > 0
        print('Familia', r, 'máscara', mascara)
        dp = [f for f in saldos if f['base'] == r]
        assert len(dp) == 75
        for f in dp:
            k, b = f['padre'], f['nivel']
            assert k % 65536 == r % 65536 and f['mascara'] == mascara and f['signo'] == 1
            t = anteriores[k, b]
            retiradas = sum(t[i] for i in ('d', 'di', 'dd', 'di_d', 'doble', 'derecha'))
            assert f['descuento'] == 3**b-retiradas


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('saldos', 'columnas'):
        p.add_argument('--'+campo, type=Path, required=True)
    verificar(p.parse_args())
