"""Vuelve a leer el árbol original y contrasta por dos métodos sus cortes."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re

from capturar_20261213 import fila


def abiertas():
    archivo = Path(__file__).resolve().parent.parent/'raton20261212/Contraofensiva.lean'
    texto = archivo.read_text(encoding='utf-8')
    hojas = []

    def andar(modulo, r):
        tipo = next(tokens)
        if tipo == 'partir':
            andar(2*modulo, r)
            andar(2*modulo, r+modulo)
        elif tipo == 'abierta':
            assert modulo == 589824
            hojas.append(r)

    for r in (3, 7, 15, 19, 27, 31):
        arbol = texto.split(f'def arbol{r} : Arbol :=')[1].split('theorem cubre')[0]
        tokens = iter(re.findall(r'\.(partir|abierta|regla)', arbol))
        andar(36, r)
        assert next(tokens, None) is None
    restos = Counter(x % 65536 for x in hojas)
    assert len(set(hojas)) == len(hojas) == 6815 and len(restos) == 1363
    assert all(x % 9 in (0, 1, 3, 6, 7) for x in hojas) and set(restos.values()) == {5}
    return sorted(hojas), set(restos)


def menor(y, p, h, j=0):
    # Objetivo y+3^p b. Tras j inversiones la pendiente es 2^j 3^p.
    if j+p > h:
        return None
    opciones = []
    if 3**p << j <= 1 << h:
        opciones.append((y, j, 3**p << j))
    if p and y % 3:
        doble = menor(2*y, p, h, j+1)
        if doble:
            opciones.append(doble)
        if y % 3 == 2:
            impar = menor((2*y-1)//3, p-1, h, j+1)
            if impar:
                opciones.append(impar)
    return min(opciones, default=None)


def corte(r, h):
    y, p = r, 0
    for _ in range(h):
        p += y % 2
        y = (3*y+1)//2 if y % 2 else y//2
    assert p > 0 and y > 2
    return y, p


def pruebas(r, h, y, p, buscar):
    directo = buscar(y, p)
    evento = bool(directo and directo[0] < r)
    c = y % 3
    if c:
        iz = buscar((y-c)//3, p-1)
        de = buscar(3*y+c, p+1)
        if iz and de and max(iz[0], de[0]) < r:
            return evento, c
    return evento, 0


def desde_origenes(restos, h):
    # Recorrer los b iniciales y sus dos coeficientes. No se invierte T.
    destinos = defaultdict(set)
    entradas = {}
    for r in restos:
        y, p = corte(r, h)
        entradas[r] = (y, p)
        destinos[y].add(p)
        c = y % 3
        if c:
            destinos[(y-c)//3].add(p-1)
            destinos[3*y+c].add(p+1)
    primeros = {}
    for b in range(1, max(restos)):
        x, q = b, 0
        for j in range(h+1):
            for p in destinos.get(x, ()):
                if p >= q and 3**(p-q) << j <= 1 << h:
                    primeros.setdefault((x,p), (b, j, 3**(p-q) << j))
            x, bit = divmod(x, 2)
            if bit:
                x = 3*x+2
                q += 1
    return {r: pruebas(r, h, y, p, lambda x,s: primeros.get((x,s)))
            for r,(y,p) in entradas.items()}


def tableros(hasta):
    hojas, base = abiertas()
    restos = base
    anterior = set()
    print("h total F C2 F∩C2 C1 F∩C1 previas perdidas_sin_1 perdidas_con_1 cubiertas")
    for h in range(16, hasta+1):
        resultados = {r: pruebas(r, h, *corte(r, h), lambda y,p: menor(y,p,h)) for r in restos}
        assert resultados == desde_origenes(restos, h)
        f = {r for r,(d,c) in resultados.items() if d}
        dos = {r for r,(d,c) in resultados.items() if c == 2}
        uno = {r for r,(d,c) in resultados.items() if c == 1}
        viejo, completo = f | dos, f | dos | uno
        print(h, len(restos), len(f), len(dos), len(f & dos), len(uno), len(f & uno),
              len(anterior), len(anterior-viejo), len(anterior-completo), len(completo))
        assert anterior <= completo
        if h == 16:
            assert completo == {39423, 52223, 59135} == dos
            nuevas = [x for x in hojas if x % 65536 in completo]
            print('Retiradas', nuevas)
            print('Originales y pendientes', len(hojas), len(hojas)-len(nuevas))
            for r in sorted(dos):
                y,p = corte(r, h)
                print("Fila", r, "centro", y, p, "izquierda", menor((y-2)//3,p-1,h),
                      "derecha", menor(3*y+2,p+1,h))
        else:
            print("Perdidas sin 1", sorted(anterior-viejo))
        for serie, c in [('raton_dos',dos), ('raton_dos_uno',dos|uno)]:
            yield fila(serie, 16, h, {r: (r in f, r in c) for r in restos})
        anterior = {r+m for r in completo for m in (0, 1<<h)}
        restos = {r+m for r in restos for m in (0, 1<<h)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.hasta < 16:
        parser.error('El certificado inicial parte de 16')
    lineas = [json.dumps(f, separators=(',', ':')) for f in tableros(args.hasta)]
    if args.salida:
        args.salida.write_text('\n'.join(lineas)+'\n', encoding='utf-8')
