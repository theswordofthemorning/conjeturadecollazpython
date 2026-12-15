"""Cruces B01 y prueba de tamaño para el catálogo de ventanas del 14."""
from argparse import ArgumentParser
import json
from pathlib import Path

from control_bandas_fase3 import punto
from control_continuaciones import decidir, potencias
from control_terminal import AQUI, INICIO, FIN, NOMBRE, seleccion


def balance(ruta):
    previas = list(map(json.loads, (AQUI/'testigos_continuaciones_20261214.jsonl').read_text().splitlines()))
    nuevas = list(map(json.loads, (ruta/NOMBRE).read_text().splitlines()))
    usos = seleccion(previas)
    assert {l: xs for l, z, w, p, xs, sha, grupos in nuevas} == usos
    datos = {l: (z, w, p, grupos) for l, z, w, p, xs, sha, grupos in nuevas}
    xs = sorted(L for v in usos.values() for L in v)
    tablas = potencias()
    todos = set(range(INICIO, FIN+1))
    carencias, topes = [], []
    puntos = []
    for nivel, nombre in enumerate(('altura', 'resto', 'terna')):
        fija = set()
        cubren = [set() for _ in range(3)]
        testigos = {}
        for l, z, w, anteriores in previas:
            p, a, b, gs = anteriores[-1]
            s = 23715*l//100000
            if not nivel:
                assert z >= 2**32 and p <= 52
                inferior = s-32+(25781*z).bit_length()-1
                carencias.append((10000*inferior-2371*(l+8+p), l))
                if 25781*((z << (s-32))+2)+l+22 <= 2**65536:
                    topes.append((l+8+p, l))
            if l in datos:
                assert datos[l][:3] == (z, w, p)
                gs = datos[l][3][nivel][3]
                fija.update(L for L in usos[l] if 2**(L-l-8) <= gs[1])
            for m, g in enumerate(gs[:3], 1):
                for L in range(l+8, min(l+7+g.bit_length(), FIN)+1):
                    if decidir(l, m, z, L, tablas, 0):
                        cubren[m-1].add(L)
                        if L in (279062, 286196, 295446):
                            testigos.setdefault(L, []).append((l, p, m, L-l-8, g))
        dos = cubren[0] | cubren[1]
        tres = dos | cubren[2]
        assert fija <= dos and todos-dos <= set(xs)
        print(nombre, 'sin cubrir con uno, dos y tres', len(todos-cubren[0]), len(todos-dos),
              len(todos-tres), sorted(todos-tres))
        print(nombre, 'en las 908, ventana fija y libre con dos', len(fija), len(dos & set(xs)))
        print(nombre, 'tres fronteras', testigos)
        for serie, anterior, posterior in [('abc_terminal_dos', fija, dos), ('abc_terminal_sitios', dos, tres)]:
            codigos = [int(x in anterior)+2*int(x in posterior) for x in xs]
            fila = punto(serie, 2372, nivel, xs, codigos)
            fila['fecha'] = '2026-12-15'
            puntos.append(fila)
    assert tres == todos
    print('Ventanas, refinadas, longitudes y selección', len(previas), len(datos), len(todos), len(xs))
    print('Mínimo de z y longitud', min((z, l) for l, z, w, r in previas))
    print('Déficit entero mínimo en g=2371 y longitud', min(carencias))
    print('Última L posible sólo por separación y longitud base', max(topes))
    with (ruta/'clases_terminal_20261215.jsonl').open('w', encoding='utf-8') as archivo:
        for fila in puntos:
            print(json.dumps(fila, separators=(',', ':')), file=archivo)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio', type=Path, required=True)
    balance(parser.parse_args().directorio)
