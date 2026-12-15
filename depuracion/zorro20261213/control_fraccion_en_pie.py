"""Primera visita directa por palabra de paridad que conserva la altura en todos los cortes."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from control_pares_separados import padres
from control_rama_impar import inversas
from control_salida_ocho import escribir


def primera(n, h, x, w):
    espera = False
    for m, _, b in inversas(x, w+2, h):
        if m < n:
            return 2
        if b < 9 << h:
            espera = True
    return int(espera)


def mascaras(r, x, w, tope):
    # La letra más antigua es el bit más significativo. Sólo se anotan
    # primeras visitas en las ramas con altura suficiente en todo prefijo.
    nuevas = [(r, x, w, 0)]
    for h in range(16, tope+1):
        capa, nuevas = nuevas, []
        directas = tardias = 0
        for n, y, p, s in capa:
            if 3**p < 1 << h:
                continue
            regla = primera(n, h, y, p)
            if regla == 2:
                directas |= 1 << s
            elif regla == 1:
                tardias |= 1 << s
            elif h < tope:
                for i in (0, 1):
                    z = y+i*3**(p+2)
                    a = z % 2
                    nuevas.append((n+i*(9 << h), z//2+a*(z+1), p+a, 2*s+a))
        yield directas, tardias


def ejecutar(salida, tope):
    cuenta = Counter()
    with (salida/'fraccion_en_pie_20261215.jsonl').open('w', encoding='utf-8') as f:
        for r, x, w in padres():
            fila = []
            for h, (d, t) in enumerate(mascaras(r, x, w, tope), 16):
                cuenta[h, 2] += d.bit_count()
                cuenta[h, 1] += t.bit_count()
                fila.append([format(d, 'x'), format(t, 'x')])
            escribir(f, [r, w, fila])
    print('Corte, enlaces nuevos desde el inicio de la clase y sólo desde una cola')
    for h in range(16, tope+1):
        print(h, cuenta[h, 2], cuenta[h, 1])


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida', type=Path, required=True)
    parser.add_argument('--tope', type=int, required=True)
    args = parser.parse_args()
    ejecutar(args.salida, args.tope)
