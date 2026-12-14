"""Control físico del primer suceso y contraste de las seis clausuras de Lean."""
from argparse import ArgumentParser
import json
from pathlib import Path

from capturar_20261213 import fila
from certificar_cajas import CAJAS, cerrar
from control_reinicios import avanzar, padres, paso
from control_vigentes import CORTO, A, B, ENTRADA, FINAL, FUSION

PREVIAS = [(h, r) for r, h, *_ in (CORTO, A, B, ENTRADA, FINAL, FUSION)]
U = (55, 10115957110341615)
D = (56, 20231914220683231)
E = (60, 959084733073588219)
CIERRES = [(85, 2147370423861796143217823), (70, 1046490367447873666175),
           (73, 8822923322219791646703)]
DIRECTAS = [(90, 142534660967186734317043707), (72, 4258911525195158126587),
            (76, 23406284542013511565307)]
PIEZAS = PREVIAS+[U, D, E]+CIERRES+DIRECTAS
ESQUINAS = [(7, 53207), (8, 43649), (9, 40445)]


def camino(h, n):
    x, y = n, n+1
    p = q = 0
    k, c = 0, 1
    for i in range(1, h+1):
        assert x != y and (x % 2 or y % 2)
        p += x % 2
        q += y % 2
        x, y = paso(x), paso(y)
        a, b = abs(p-q), 3**abs(p-q)
        z = x-b*y if p > q else y-b*x if q > p else abs(x-y)
        assert (a, z) in avanzar(k, c)
        k, c = a, z
        assert not k or c % 3
        assert i == h or k or c > 1
        yield i, k, c, p, q, x, y
    assert p == q and abs(x-y) <= 1


def inversa(k_max, c_max, raiz):
    # Inversión independiente desde la llegada, en las coordenadas con signo.
    # Para volver a vecinos se pasa por (1,-1) y luego, hacia atrás, (2,1).
    vistos = {(0, 0 if raiz == 1 else 1)}
    cola = list(vistos)
    for k, c in cola:
        for i, j in padres(k, c):
            if i and j % 3 == 0 or (i, j) in vistos:
                continue
            if (k_max and i > k_max) or (c_max and abs(j) > c_max):
                continue
            assert i > 0
            assert (k, c) in avanzar(i, j)
            vistos.add((i, j))
            cola.append((i, j))
    if raiz == 2:
        vistos.remove((1, -1))
    return {(k, c) for k, c in vistos if k}


def escalon(s):
    return max(2, 2*s-1), 3*4**s


def caja(h, r):
    fisica = list(camino(h, r))
    alzada = list(camino(h, r+(1 << h)))
    for a, b in zip(fisica, alzada):
        i, k, c, p, q, x, y = a
        assert a[:5] == b[:5]
        assert b[5]-x == 3**p << (h-i) and b[6]-y == 3**q << (h-i)
    maxk = max(k for _, k, *_ in fisica)
    maxc = max(abs(c) for _, _, c, *_ in fisica)
    caja_min = next(s for s in range(1, 11)
                    if maxk <= escalon(s)[0] and maxc <= escalon(s)[1])
    baja = next((i for i, _, _, p, *_ in fisica if 3**p < 2**i), None)
    primera = next((i for i, _, _, _, _, x, _ in fisica if x < r), None)
    if (h, r) == (2, 1):
        assert baja == 2 and primera is None
    else:
        assert primera == baja
    print(h, fisica[-1][3], maxk, maxc, baja, caja_min,
          'retorno' if fisica[-1][2] else 'fusión')
    return fisica


def medir(maximo):
    for nombre, k, c, raiz in CAJAS:
        assert inversa(k, c, raiz) == set(cerrar(k, c, raiz))
    print('Seis clausuras cotejadas desde los dos destinos')
    print('h s K C primera pendiente inferior a uno, escalón mínimo y llegada')
    caminos = {(h, r): caja(h, r) for h, r in PIEZAS}
    for pieza, esquina in zip([E]+DIRECTAS, [(7, 3563)]+ESQUINAS):
        ruta = caminos[pieza]
        assert (max(a[1] for a in ruta), max(abs(a[2]) for a in ruta)) == esquina
        assert all(3**p > 2**i for i, _, _, p, *_ in ruta)
    for h, r in PREVIAS:
        for s in range(1, 11):
            k_max, c_max = escalon(s)
            fuera = [i for i, k, c, *_ in caminos[h, r] if k > k_max or abs(c) > c_max]
            if not fuera:
                break
            print('h escalón fuera primera última', h, s, len(fuera), fuera[0], fuera[-1])
    for s in range(1, maximo+1):
        k_max, c_max = escalon(s)
        datos = {r: (True, True) for h, r in PIEZAS}
        for t in range(1, 91):
            for (h, r), ruta in caminos.items():
                if t <= h:
                    i, k, c, p, *_ = ruta[t-1]
                    f, cabe = datos[r]
                    datos[r] = f and 3**p > 2**i, cabe and k <= k_max and abs(c) <= c_max
            punto = fila('cajas', s, t, datos)
            punto['bits'] = 90
            if t == 90:
                ambos = len(punto['ambas'])
                print('escalón F C ambas', s, len(punto['formula'])+ambos, len(punto['copa'])+ambos, ambos)
            yield punto


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--escalones', type=int, choices=range(1, 11), required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    datos = list(medir(args.escalones))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(p, separators=(',', ':'))+'\n' for p in datos),
                               encoding='utf-8')
