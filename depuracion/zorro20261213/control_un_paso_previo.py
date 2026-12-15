"""Primera visita de reloj uno sin descenso. Comparar el criterio con todas las palabras."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from control_pares_separados import padres
from control_salida_ocho import escribir
from control_peso_en_pie import ampliar, bits, firmes


def permite(h, w, c, d):
    for v in range(d+1):
        if not 2**(h+d) <= 3**(w+v) or 2*3**(w+v) >= 3*2**(h+d):
            continue
        if v == 0 and c == 2**(d+1) % 3:
            return True
        if v and d >= v+2:
            return True
    return False


def opciones(w, c, tope):
    # La puesta a dos tras I y el cambio de signo tras P corresponden
    # al sitio al final del corte, no al origen ni al peso del visitante.
    capa = [(w, c, 0)]
    for d in range(tope-15):
        nuevas = []
        mascara = 0
        for v, a, s in capa:
            if 3**v < 1 << (16+d):
                continue
            if a == 2 and 2*3**v < 3 << (16+d):
                mascara |= 1 << s
            nuevas.extend([(v, 3-a, 2*s), (v+1, 2, 2*s+1)])
        assert bool(mascara) == permite(16, w, c, d)
        yield mascara
        capa = nuevas


def ejecutar(ruta, tope):
    origenes = {r: (w, x%3) for r, x, w in padres()}
    grupos = Counter(origenes.values())
    actuales = {p: list(opciones(*p, tope)) for p in grupos}
    primeras = Counter()
    hasta = {}
    for p, numero in sorted(grupos.items()):
        d = next(i for i, m in enumerate(actuales[p]) if m)
        primeras[16+d] += numero
        viejo = 0
        serie = []
        for i, m in enumerate(actuales[p]):
            viejo = ampliar(viejo) & firmes(p[0], i) | m
            serie.append(viejo)
        hasta[p] = serie
        print('Peso, resto, padres, primera fecha, palabras, hasta 25',
              *p, numero, 16+d, actuales[p][d].bit_count(), serie[9].bit_count())
    print('Primeras fechas', sorted(primeras.items()))
    with (ruta/'un_paso_previo_20261215.jsonl').open('w') as tabla:
        for (w, c), numero in sorted(grupos.items()):
            escribir(tabla, [w, c, numero, [format(m, 'x') for m in actuales[w, c]]])
    total = Counter()
    visitas = Counter()
    solo = Counter()
    corte = Counter()
    for r, w, fila in map(json.loads, (ruta/'fraccion_en_pie_20261215.jsonl').read_text().splitlines()):
        p = origenes[r]
        assert p[0] == w
        previas = 0
        for d, (entrada, tardias) in enumerate(fila):
            v = firmes(w, d)
            todas = ampliar(previas) & v | int(entrada, 16)
            uno = hasta[p][d]
            assert not int(tardias, 16) and not uno & ~todas
            h = 16+d
            total[h] += v.bit_count()
            visitas[h] += todas.bit_count()
            solo[h] += uno.bit_count()
            corte[h] += actuales[p][d].bit_count()
            previas = todas
    with (ruta/'cruce_un_paso_20261215.jsonl').open('w') as archivo:
        for h in sorted(total):
            escribir(archivo, dict(serie='cruce_un_paso', fecha='2026-12-15', indice=h, plazo=1,
                                  total=total[h], formula=solo[h], copa=visitas[h], ambas=solo[h]))
            print('H, vivas, reloj uno justo en H, hasta H, cualquier F', h, total[h],
                  corte[h], solo[h], visitas[h])
    for p, mascaras in actuales.items():
        for d, m in enumerate(mascaras):
            assert not m & ~firmes(p[0], d)
            for s in bits(m):
                assert 2*3**(p[0]+s.bit_count()) < 3 << (16+d)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--tope', type=int, required=True)
    args = parser.parse_args()
    ejecutar(args.ruta, args.tope)
