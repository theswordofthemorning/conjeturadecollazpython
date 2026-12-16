"""Comparar las dos particiones y cruzarlas con el censo de paso nueve."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from control_posteriores import avanzar, minimo, resumen


def escribir(ruta, nombre, filas):
    with (ruta/nombre).open('w', encoding='utf8') as f:
        for v in filas:
            print(json.dumps(v, ensure_ascii=False, separators=(',', ':')), file=f)


def validar(lab, ruta):
    filas = {}
    previas = {}
    for linea in (lab/'despues30.txt').read_text().splitlines():
        r, h, w, t, _, a, _, _ = map(int, linea.split())
        if h in (16, 19, 30):
            previas[r, h, w] = (t, a)
    detalle, cruces = [], []
    for h in (16, 19, 30):
        archivo = (lab/f'cuarto{h}.txt').read_bytes()
        assert archivo == (lab/f'bl{h}.txt').read_bytes()
        print('H, filas, SHA-256', h, len(archivo.splitlines()), sha256(archivo).hexdigest())
        padres, nuevo, sin, por_peso = Counter(), Counter(), Counter(), Counter()
        clases = {}
        for linea in archivo.splitlines():
            r, i, w, cero, una, dos, *otras, base = map(int, linea.split())
            assert h == i and len(otras) == 7 and not any(otras)
            total = cero+una+dos+base
            assert previas.pop((r, h, w)) == (total, base)
            padres[r] += total
            nuevo[r] += una+2*dos
            sin[r] += 9*(total-base)-una-2*dos
            for j, x in enumerate((total, base, cero, una, dos)):
                por_peso[w, j] += x
            u = clases.setdefault(r%9, [0]*5)
            for j, x in enumerate((total, base, cero, una, dos)):
                u[j] += x
        assert len(padres) == 6800 and min(sin.values()) > 0
        print('Padres con ganancia, mínimo de extensiones pendientes', sum(a>0 for a in nuevo.values()),
              min((v, k) for k, v in sin.items()))
        print('Resto, total, F9, cero, una, dos')
        for r, v in sorted(clases.items()):
            print(r, *v)
        if h == 30:
            escribir(ruta, 'por_resto_cuarto_20261215.jsonl',
                     [[r, *v] for r, v in sorted(clases.items())])
        for w in sorted(set(w for w, _ in por_peso)):
            t, a, z, u, d = [por_peso[w, j] for j in range(5)]
            detalle.append([h, w, t, a, z, u, d])
            if h == 30:
                filas[w] = [9*t, 9*a, 9*a+u+2*d]
        t = sum(padres.values())
        a = sum(v[1] for v in clases.values())
        g = sum(nuevo.values())
        assert sum(sin.values()) == 9*(t-a)-g
        print('Sobre la partición fina en pie', 9*t, 9*a, g, 9*a+g)
        total = 6800*2**(h-16)
        print('Unión con descensos y ganancia', Fraction(9*(total-t+a)+g, 9*total),
              Fraction(g, 9*total), 'entre pendientes', Fraction(g, 9*(t-a)))
        for k in (2, 3, 4, 5):
            cruces.append(dict(serie='paso_ternario', fecha='2026-12-15', indice=h, plazo=k,
                               total=9*t, formula=9*a, copa=9*a+(g if k>=4 else 0), ambas=9*a))
    assert not previas
    escribir(ruta, 'pesos_cuarto_20261215.jsonl', detalle)
    escribir(ruta, 'cruce_cuarto_20261215.jsonl', cruces)
    for h in (30, 31, 32):
        print('Corte de propagación', h, resumen(filas))
        for x, y in [(lambda t, a, b: t, lambda t, a, b: b),
                     (lambda t, a, b: t, lambda t, a, b: b-a),
                     (lambda t, a, b: t-a, lambda t, a, b: b-a)]:
            v, w = minimo(filas, h, x, y)
            print('Mínimo de sumas parciales', v, w, int(10000*v))
        filas = avanzar(filas, h)


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--lab', type=Path, required=True)
    opciones.add_argument('--ruta', type=Path, required=True)
    validar(**vars(opciones.parse_args()))
