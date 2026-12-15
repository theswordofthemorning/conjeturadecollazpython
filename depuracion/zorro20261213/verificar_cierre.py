"""Bordes del descenso, recorridos de índices y salida de veinte filas."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path

from verificar_bloques import avanza


def caidas(ruta, pendientes):
    # Máximo aditivo para w impares al final. Basta mirar el peso máximo
    # que puede cruzar la barrera desde arriba en ese paso.
    topes = {}
    for h in range(17, 31):
        w = max(i for i in range(h) if 3**i < 2**h)
        if 3**w >= 2**(h-1):
            topes[h] = ((3**w-2**w) << (h-w))//(2**h-3**w)
    print('Mayor origen que requiere control de borde por fecha', topes)
    originales = json.loads(pendientes.read_text())
    assert len(set(originales)) == 6800 and max(topes.values()) < 589824
    bordes = Counter()
    for n in originales:
        assert 0 < n < 589824
        y = n
        a = 1
        for h in range(1, 31):
            if y % 2:
                y = 3*y+1
                a *= 3
            y //= 2
            if a < 2**h:
                assert h > 16 and y < n
                if n <= topes[h]:
                    bordes[h] += 1
                break
    print('Primeros cruces en el intervalo de borde y total', sorted(bordes.items()),
          sum(bordes.values()))
    print('H clases descensos reunionesAdicionales total fracción en padres y global')
    for fila in map(json.loads, (ruta/'cruce_posteriores_20261215.jsonl').read_text().splitlines()):
        h = fila['indice']
        total = 6800 << (h-16)
        caen = total-fila['total']
        unidas = fila['copa']
        masa = Fraction(caen+unidas, total)
        print(h, total, caen, unidas, caen+unidas, masa, 1-(1-masa)*Fraction(6800,589824))


def clases(ruta):
    # Comprobar en cada hoja la partición y cada igualdad entre índices.
    estadisticas = defaultdict(list)
    celdas = defaultdict(list)
    for s in (ruta/'caminos_una_clase_20261215.txt').read_text().splitlines():
        *k, palabra = s.split()
        m, r, a, b = map(int, k)
        assert 0 < b <= a
        celdas[m, r].append((a, b))
        estadisticas[m, r].append(len(palabra))
        for v in (0, 1, 7, 2**65):
            inicio = n = a*v+b
            for paso in map(int, palabra):
                x = (4*n-1, (n+1)//4, (3*n+1)//4, (4*n-1)//3, 2*n//3, 3*n//2,
                     2*n, 3*n, n//2, n//3)[paso]
                y, z = 2*n-1, 2*x-1
                assert x > 0
                if paso < 6:
                    assert any(avanza(y, i)[0] == avanza(z, j)[0]
                               for i in range(4) for j in range(4))
                else:
                    assert min(n,x)%m == r and max(n,x) in (2*min(n,x), 3*min(n,x))
                n = x
            assert 0 < n < inicio or n == inicio == 1
    for k, hojas in celdas.items():
        d = max(a for a, _ in hojas)
        cuenta = Counter(i for a, b in hojas for i in range(b,d+1,a))
        assert all(d%a == 0 for a, _ in hojas) and len(cuenta) == d and max(cuenta.values()) == 1
        pasos = estadisticas[k]
        print('Clase, hojas, módulo común, aristas, máximo', k, len(hojas), d,
              sum(pasos), max(pasos))
    return set(celdas)


def parciales(ruta, admitidas):
    grupos = defaultdict(list)
    for i, (_, h, n, _, _, completa, *_) in enumerate(map(json.loads,
            (ruta/'treinta_calendarios_20261215.jsonl').read_text().splitlines())):
        if completa:
            continue
        x, w = avanza(n, h)
        C, resto = divmod(x+1, 9)
        assert resto == 0 and 0 < C < 3**w <= 9 << h and C < n
        d = 3 if C%3 == 0 else 1
        assert C % (3*d) != 0
        m = 12*d
        r, = [k for k in range(3, m, 4) if k%(3*d) == C%(3*d)]
        assert (m, r) in admitidas
        grupos[m, r].append(i)
        for j in (1, 2, 3, 17):
            u = 4**j
            t = (u*3-C)*pow(3, -w, 4*u)%(4*u)
            origen = n+(9*t << h)
            q, resto = divmod(C+3**w*t, u)
            assert resto == 0 and q%m == r and 0 < 2*q-1 < 4*q-1 < origen
            a = (3*q-1)//4
            assert avanza(2*q-1, 3)[0] == a
            assert avanza(4*q-1, 4)[0] == 9*a+2
            assert avanza(origen, h+2*j)[0]%4 == 2
            assert 4*avanza(origen, h+2*j+2)[0]+1 == 9**(j+1)*(4*a+1)
    print('Filas parciales por clase', dict(grupos))
    assert len(grupos)==4 and sum(map(len, grupos.values()))==20


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    args = parser.parse_args()
    caidas(args.ruta, args.pendientes)
    parciales(args.ruta, clases(args.ruta))
