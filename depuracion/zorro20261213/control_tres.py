"""Doble censo y cruce con los pendientes de paso nueve al corte 30."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from control_posteriores import avanzar, minimo, resumen


def matriz(lab, salida):
    original = lab / 'tres16.txt'
    assert original.read_bytes() == (lab / 'nucleos16.txt').read_bytes()
    print('Dos cálculos de los tres sitios, SHA-256', sha256(original.read_bytes()).hexdigest())
    ramas = {n: (b, c, d) for n, b, c, d in
             (map(int, s.split()) for s in original.read_text().splitlines())}
    assert len(ramas) == 6800
    assert (lab/'cuarto30.txt').read_bytes() == (lab/'bl30.txt').read_bytes()
    restos = Counter()
    pesos = {}
    for linea in (lab/'cuarto30.txt').read_text().splitlines():
        n, h, w, cero, una, dos, *otras, cubiertas = map(int, linea.split())
        assert h == 30 and not any(otras)
        t = cero+una+dos
        restos[n] += t
        a = pesos.setdefault(w, [0, 0, 0])
        a[0] += cubiertas+t
        a[1] += cubiertas
        a[2] += t*sum(ramas[n])
    assert set(restos) == set(ramas)
    with salida.open('w', encoding='utf8') as f:
        for n, t in sorted(restos.items()):
            print(n, t, *ramas[n], file=f)
    with salida.with_name('pesos_tres_20261215.jsonl').open('w', encoding='utf8') as archivo:
        for w, v in sorted(pesos.items()):
            print(json.dumps([w, *v], separators=(',', ':')), file=archivo)
    for h in (30, 31, 32):
        print('Corte, total, base y extensiones nuevas', h, *resumen(pesos))
        for u, v in [(lambda t, a, b: t, lambda t, a, b: a*3**14+b),
                     (lambda t, a, b: t-a, lambda t, a, b: b)]:
            razon, w = minimo(pesos, h, u, v)
            print('Mínimo de sumas parciales por diez mil, peso', int(10000*razon/3**14), w)
        pesos = avanzar(pesos, h)


def informe(ruta, salida):
    filas = [list(map(int, l.split())) for l in salida.read_text().splitlines()]
    total = 6800*2**14*3**14
    sin = sum(f[1] for f in filas)
    assert sin == 34575106 and len(filas) == 6800
    base = total-sin*3**14
    print('Padres, SHA-256', len(filas), sha256(salida.read_bytes()).hexdigest())
    print('Enlaces por etapa, padres con ganancia y proporción del total')
    etapas = []
    for i in (2, 3, 4):
        ganancia = sum(f[i]*f[1] for f in filas)
        etapas.append(ganancia)
        print(ganancia, sum(f[i] > 0 for f in filas), Fraction(ganancia, total))
    anterior = json.loads((ruta/'cruce_destinos_20261215.jsonl').read_text().splitlines()[-1])
    assert (total, base+etapas[0]) == (anterior['total'], anterior['copa'])
    ganadas = base+sum(etapas)
    print('Cubiertas, total, fracción', ganadas, total, Fraction(ganadas, total))
    print('Ganancia frente a los dos destinos', Fraction(sum(etapas[1:]), total))
    print('Entre las 34575106', Fraction(sum(etapas), total-base))
    print('Mínimo pendiente y padre', min((t*(3**14-b-c-d), n) for n, t, b, c, d in filas))
    assert all(t > 0 and b+c+d < 3**14 for n, t, b, c, d in filas)
    with (ruta/'cruce_tres_sitios_20261215.jsonl').open('w', encoding='utf8') as f:
        for paso, q in enumerate(etapas):
            fila = dict(serie='tres_sitios', fecha='2026-12-15', indice=30, plazo=paso,
                        total=total, formula=base, copa=base+q, ambas=base)
            print(json.dumps(fila, separators=(',', ':')), file=f)
            base += q


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--lab', type=Path)
    args = p.parse_args()
    salida = args.ruta/'padres_tres_20261215.txt'
    if args.lab:
        matriz(args.lab, salida)
    informe(args.ruta, salida)
