"""Identidad de hojas para árboles ternarios y cortes de las tres filas de Tritonas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from control_precision import CATEGORIAS, clase
from control_ruptura import FILAS, capas


def arbol(mascara, profundidad):
    """Contar hojas puras por recursión. El primer nivel sólo tiene dos ramas."""
    n = 2*3**(profundidad-1)

    def recorrer(valor, ancho):
        if valor == 0:
            return 1
        if valor == (1 << ancho)-1:
            return -1
        paso = ancho//(2 if ancho == n else 3)
        limite = (1 << paso)-1
        return sum(recorrer((valor >> i) & limite, paso) for i in range(0, ancho, paso))

    return recorrer(mascara, n)


def exhaustivo(profundidad):
    n = 2*3**(profundidad-1)
    bloques = [(i, ancho, (1 << ancho)-1)
               for ancho in [n]+[3**j for j in range(1, profundidad)]
               for i in range(0, n, ancho)]
    histograma = Counter()
    for mascara in range(1, (1 << n)-1):
        suma = 0
        for i, ancho, limite in bloques:
            aceptadas = ((mascara >> i) & limite).bit_count()
            if 0 < aceptadas < ancho:
                suma += (ancho-2*aceptadas)*(n//ancho)
        diferencia = arbol(mascara, profundidad)
        assert 2*suma == n*diferencia
        histograma[diferencia] += 1
    print('Profundidad', profundidad, 'árboles no constantes', sum(histograma.values()),
          'balance de hojas', sorted(histograma.items()))


UNIDADES = tuple(u for u in range(81) if u % 3)
MARCAS = {
    'todas': set(UNIDADES),
    'extra': {u for u in UNIDADES if u % 3 == 1 or u % 9 in (2, 5)},
    'corta': {u for u in UNIDADES if u % 3 == 1 or u % 9 == 2},
    'media': {u for u in UNIDADES if u % 3 == 1 or u % 27 == 2},
    'exacta': {u for u in UNIDADES if u % 3 == 1 or u == 56},
}


def prefijos(marca):
    niveles = []
    for d in range(5):
        respuestas = {}
        for u in UNIDADES:
            respuestas.setdefault(u % 3**d, set()).add(u in marca)
        niveles.append(Counter(next(iter(v)) if len(v) == 1 else None
                               for v in respuestas.values()))
    return niveles


def contar(niveles, h, j):
    union = Counter()
    for l, _, _, _, umbral, a in FILAS:
        actual = Counter()
        for k in range(1, j+1):
            d = min(j-k, 4)
            factor = 3**(j-k-d)
            for s in range(h-l):
                f = max(k-4, 0)+min(s, 4-a) <= umbral
                if s == h-l-1:
                    posibles = {None: 2}
                else:
                    posibles = {True: 1 << (h-l-s-2), False: 1 << (h-l-s-2)}
                for admitida, m in niveles[d].items():
                    for fusion, b in posibles.items():
                        actual[clase(f, admitida, fusion)] += b*m*factor
        if niveles == prefijos(MARCAS['exacta']):
            assert actual == capas(l, umbral, a, h, j)
        union.update(actual)
    return union


def comparar(bits, ternarias):
    for nombre, marca in MARCAS.items():
        assert MARCAS['exacta'] <= marca
        niveles = prefijos(marca)
        orden = sorted(UNIDADES, key=lambda u: tuple(u//3**i % 3 for i in range(4)))
        mascara = sum(1 << i for i, u in enumerate(orden) if u in marca)
        balance = arbol(mascara, 4) if len(marca) < 54 else 0
        internos = sum(n[None] for n in niveles)
        masas = {}
        ejemplo = []
        for h in range(14, bits+1):
            for j in range(13, ternarias+1):
                datos = contar(niveles, h, j)
                n = 49*2**(h-11)*3**(j-1)
                assert sum(datos.values()) == n
                u = sum(datos[k] for k in CATEGORIAS[-3:])
                assert 2*u == 2*31*len(marca)*3**(j-11)+internos*49*2**(h-11)+3*balance
                masas[h, j] = Fraction(u, n)
                if h > 14 and j > 13:
                    delta = masas[h-1, j-1]-masas[h, j-1]-masas[h-1, j]+masas[h, j]
                    assert delta*n == 3*balance
                if (h, j) == (14, 13):
                    ejemplo = [datos['seleccion'], u, datos['seleccion']+u]
                if nombre != 'exacta':
                    yield dict(serie='hojas_'+nombre, fecha='2026-12-13', bits=h, ternarias=j,
                               total=n, **{k: datos[k] for k in CATEGORIAS})
        print(nombre, len(marca), internos, balance, *ejemplo)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--profundidad', type=int, choices=(1, 2, 3), required=True)
    parser.add_argument('--bits', type=int, required=True)
    parser.add_argument('--ternarias', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.bits < 14 or args.ternarias < 13:
        parser.error('El primer corte exige h≥14 y J≥13')
    exhaustivo(args.profundidad)
    print('marca, unidades, internos, balance, incluidas, indecisas, posibles a 14 y 13')
    filas = list(comparar(args.bits, args.ternarias))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                              encoding='utf-8')
