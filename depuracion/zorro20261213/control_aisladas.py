"""Cruzar el grafo con la inducción simultánea y comprobar las salidas."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from control_coste_acceso import preimagenes
from control_fechas_grafo import prefijo


def sin_visitante(k, sitios, H):
    # Búsqueda inversa desde la unión de ambos prefijos.
    x, y = 9*k+2, 81*k+20
    vistos = set(sitios)
    nivel = sitios
    for j in range(H+1):
        hijos = set()
        for z in nivel:
            if (z % 9 == 2 and z < x) or (z % 81 == 20 and z < y):
                return False
            if j < H and z % 3:
                hijos.update(preimagenes(z))
        nivel = hijos-vistos
        vistos.update(nivel)
    return True


def directas(h, H):
    for k in range(2**h, 2**(h+1)):
        x = 9*k+2
        p = set(prefijo(x, H))
        if 12*(min(p)+1) <= x:
            continue
        q = set(prefijo(9*x+2, H))
        if not p.isdisjoint(q) and 12*(min(q)+1) > x and sin_visitante(k, p|q, H):
            yield k


def comprobar_salidas(dobles, ruta, H, informar=True):
    # Si la fecha es J, no puede haber corte ni visitante hasta J-1.
    # Se comprueba todo el complemento de los testigos con una pasada por
    # los visitantes. Cada sitio tiene una lista de pares (k, último paso).
    prohibidos = {}
    plazos = {}
    cortes = []
    for fila in ruta.read_text().splitlines():
        k, J, a, i, b, j, z = map(int, fila.split())
        x, y = 9*k+2, 81*k+20
        assert k in dobles and k not in plazos and H < J == max(i, j)
        assert a in (x, y) and i >= 0 and j >= 0 and z > 0
        assert list(prefijo(a, i))[-1] == z
        if b:
            assert (b % 9 == 2 and 0 < b < x) or (b % 81 == 20 and 0 < b < y)
            assert list(prefijo(b, j))[-1] == z
        else:
            assert j == 0 and 12*(z+1) <= x
            cortes.append(k)
        plazos[k] = J
        sitios = set(prefijo(x, J-1)) | set(prefijo(y, J-1))
        assert 12*(min(sitios)+1) > x
        for s in sitios:
            prohibidos.setdefault(s, []).append((k, J))
    assert plazos.keys() == dobles
    if plazos:
        tope = max(plazos.values())
        for m in range(max(plazos)):
            for a in (9*m+2, 81*m+20):
                for j in range(tope):
                    if a in prohibidos:
                        for k, J in prohibidos[a]:
                            assert m >= k or j >= J, (m, a, k, j, J)
                    a = a//2 if a % 2 == 0 else (3*a+1)//2
                    if a <= 2 and min(plazos) >= 4:
                        break
    if informar:
        print('salidas', sorted(Counter(plazos.values()).items()), 'testigos por corte', cortes)
    return plazos


def leer(ruta):
    print(ruta.name, sha256(ruta.read_bytes()).hexdigest())
    return ruta.read_text().splitlines()


def cotejar(h, H, grafo, fuertes, auxilios):
    print('altura', h, 'plazo', H, flush=True)
    datos = leer(grafo)
    assert datos[0] == 'k contacto_x contacto_y opuesto_x opuesto_y corte_x corte_y directa grafo'
    antiguos = {}
    for linea in datos[1:]:
        k, cx, cy, _, _, bx, by, directa, exito = map(int, linea.split())
        assert 2**h <= k < 2**(h+1) and k not in antiguos
        assert min(cx, cy, bx, by) >= H and min(directa, exito) > H
        antiguos[k] = (int(min(cx, bx) > H), int(min(cy, by) > H), 0)
    nuevos = {}
    for linea in leer(fuertes):
        k, x, y, d = map(int, linea.split())
        assert k not in nuevos and 2**h <= k < 2**(h+1)
        nuevos[k] = (x, y, d)
    extras = set(directas(h, H))
    assert not extras.intersection(antiguos)
    esperados = {k: v for k, v in antiguos.items() if v != (0, 0, 0)}
    esperados.update({k: (1, 1, 1) for k in extras})
    assert esperados == nuevos
    dobles = {k for k, (x, y, _) in nuevos.items() if x and y}
    print('pendientes', len(antiguos), len(nuevos), 'ganados', len(antiguos.keys()-nuevos.keys()),
          'adicionales', len(extras), 'dobles', len(dobles), flush=True)
    print(auxilios.name, sha256(auxilios.read_bytes()).hexdigest())
    plazos = comprobar_salidas(dobles, auxilios, H)
    print('reuniones aisladas', sorted((k, plazos[k]) for k in extras), flush=True)
    return dict(serie='induccion_aisladas', fecha='2026-12-16', indice=h, plazo=H, total=2**h,
                formula=2**h-len(antiguos), copa=2**h-len(nuevos),
                ambas=2**h-len(antiguos.keys() | nuevos.keys()))


def bordes(censo, salidas):
    with TemporaryDirectory() as carpeta:
        a = Path(carpeta)/'pares.txt'
        b = Path(carpeta)/'salidas.txt'
        for h in (0, 1, 2, 4, 5, 7):
            for H in (0, 1, 2, 4, 8, 15):
                run([censo, str(h), str(H), a], check=True, capture_output=True)
                run([salidas, a, '100', b], check=True)
                esperados, dobles, reuniones = [], set(), set()
                for k in range(2**h, 2**(h+1)):
                    x = 9*k+2
                    p, q = (set(prefijo(z, H)) for z in (x, 9*x+2))

                    def libre(sitios):
                        return int(12*(min(sitios)+1) > x and all(
                            sitios.isdisjoint(prefijo(z, H)) for m in range(k)
                            for z in (9*m+2, 81*m+20)))

                    izquierda, derecha, d = libre(p), libre(q), int(bool(p&q))
                    if izquierda and derecha:
                        dobles.add(k)
                        if d:
                            reuniones.add(k)
                    if k in dobles or ((izquierda or derecha) and not d):
                        esperados.append(f'{k} {izquierda} {derecha} {d}')
                assert esperados == a.read_text().splitlines()
                assert set(directas(h, H)) == reuniones
                comprobar_salidas(dobles, b, H, informar=False)
    print('36 combinaciones de borde. Coinciden los dos lados, la reunión y las primeras salidas.')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--caso', action='append', nargs=5, required=True,
                   metavar=('h', 'H', 'grafo', 'simultanea', 'auxilios'))
    p.add_argument('--salida', type=Path)
    p.add_argument('--bordes', type=Path, nargs=2, metavar=('censo', 'salidas'))
    opciones = p.parse_args()
    if opciones.bordes:
        bordes(*(ruta.resolve() for ruta in opciones.bordes))
    filas = [cotejar(int(h), int(H), Path(g), Path(s), Path(a)) for h, H, g, s, a in opciones.caso]
    if opciones.salida:
        opciones.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas))


if __name__ == '__main__':
    main()
