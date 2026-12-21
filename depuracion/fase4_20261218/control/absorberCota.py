"""Incorporar cotas por cardinalidad sin atribuirles una intersección exacta."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from proyectarCasas import contar
from saldoImpar import GRUPO, combinar, huella


def adoptar(op):
    base = contar(op.inicio)
    actual = dict(base)
    historia = []
    for i, f in enumerate(op.cotas, 1):
        fuentes = leer(f)
        assert len(fuentes) == 75
        assert {(v['padre'], v['nivel']) for v in fuentes} == {(r, k) for r in GRUPO for k in range(15)}
        for fila in fuentes:
            r, b = fila['padre'], fila['nivel']
            v, n, a = (fila[k] for k in ('antes', 'despues', 'descuento'))
            assert fila['denominador'] == (3**b << 373) and v == n+a and 0 < n <= v
            clave = r, b
            u = actual[clave]
            if i == 1:
                assert n < u <= v
            actual[clave] = min(u, n)
            historia.append((i, r, b, u, n, actual[clave]))
        print('Fuente', i, huella(f), f.name)
    # Cada casilla cuya cobertura está probada conserva la prueba en sus
    # tres subclases, aun cuando sólo dispongamos de una cota cardinal.
    saldo = []
    for r in GRUPO:
        for b in range(15):
            if b:
                actual[r, b] = min(actual[r, b], 3*actual[r, b-1])
            a, n = base[r, b], actual[r, b]
            saldo.append((r, b, a, n, a-n, 3**b << 373))
    escribir(op.salida/'eleccion.csv', 'fuente padre nivel anterior recibida minimo', historia)
    combinar(op.inicio, saldo, op.salida, op.salida/'detalle')
    final = contar(op.salida/'detalle')
    assert final == actual and len(final) == 102000
    for b in (0, 14):
        n = 3**b << 373
        peor = max(t for (r, k), t in final.items() if k == b)
        print(b, 'resto máximo a escala 10^21', peor*10**21//n)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--inicio', type=Path, required=True)
    p.add_argument('--cotas', type=Path, nargs='+', required=True)
    p.add_argument('--salida', type=Path, required=True)
    adoptar(p.parse_args())
