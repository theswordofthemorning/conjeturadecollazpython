"""Cotejo por índice y comprobación de los componentes pequeños por preimágenes."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from control_coste_acceso import avance, preimagenes


def prefijo(a, H):
    yield a
    for _ in range(H):
        a = avance(a)
        yield a


def comprobar_trio(k, l, H, lado):
    def extremos(i):
        return (9*i+2, 81*i+20)
    x, y = extremos(k)
    actual, otro = (x, y) if lado == 'x' else (y, x)
    p, q = extremos(l)
    pequeño = set()
    for z in (actual, p, q):
        pequeño.update(prefijo(z, H))
    assert set(prefijo(actual, H)) & set(prefijo(p, H))
    assert pequeño.isdisjoint(prefijo(otro, H))
    assert 12*(min(pequeño)+1) > x
    # Ningún prefijo previo distinto de los dos de l toca al componente.
    visitas = 0
    for z in pequeño:
        nivel = [z]
        for j in range(H+1):
            visitas += len(nivel)
            if j < H:
                hijos = []
            for a in nivel:
                assert a % 9 != 2 or a // 9 >= k or a == p
                assert a % 81 != 20 or a // 81 >= k or a == q
                if j < H:
                    hijos.extend(preimagenes(a))
            if j < H:
                nivel = hijos
    return min(pequeño), visitas


def leer(nombre, otro, h, L, R):
    contenido = nombre.read_bytes()
    assert contenido == otro.read_bytes()
    lineas = contenido.decode().splitlines()
    assert lineas[0] == 'k contacto_x contacto_y opuesto_x opuesto_y corte_x corte_y directa grafo'
    filas = [tuple(map(int, l.split())) for l in lineas[1:]]
    anterior = 2**h-1
    for k, x, y, p, q, s, t, u, g in filas:
        assert anterior < k < 2**(h+1)
        anterior = k
        assert all(L <= v <= R+1 for v in (x, y, p, q, s, t, u, g))
        assert x <= p and y <= q and L < g <= min(u, max(min(p, s), min(q, t)))
    print(h, L, R, 'filas', len(filas), 'sha256', sha256(contenido).hexdigest())
    return filas


def resumir(filas, h, L, R, salida):
    grupo = [f for f in filas if f[1] == L and f[2] > L]
    print('H pendientes_totales grupo contacto grafo ambos opuesto opuesto_y_grafo')
    for H in range(L, R+1):
        contacto = sum(f[2] <= H for f in grupo)
        grafo = sum(f[-1] <= H for f in grupo)
        ambos = sum(max(f[2], f[-1]) <= H for f in grupo)
        opuesto = sum(f[4] <= H for f in grupo)
        comun = sum(max(f[4], f[-1]) <= H for f in grupo)
        print(H, sum(f[-1] > H for f in filas), len(grupo), contacto, grafo, ambos, opuesto, comun)
        if salida:
            for serie, valor, cruce in [('fecha_contacto_y', contacto, ambos),
                                        ('fecha_opuesto_y', opuesto, comun)]:
                registro = dict(serie=serie, fecha='2026-12-16', indice=h, plazo=H,
                                total=len(grupo), formula=valor, copa=grafo, ambas=cruce)
                print(json.dumps(registro, separators=(',', ':')), file=salida)
    relacion = Counter('sin_contacto_ni_exito' if y == g == R+1 else
                       'simultaneo' if y == g else 'primero_contacto' if y < g else
                       'primero_grafo' for _, _, y, _, _, _, _, _, g in grupo)
    print(dict(relacion))
    simultaneos = [f for f in grupo if f[2] == f[-1] <= R]
    print('Simultáneos con corte opuesto', sum(f[4] <= f[-1] for f in simultaneos),
          'de ellos con corte propio de x', sum(max(f[4], f[5]) <= f[-1] for f in simultaneos))
    print('Éxitos en la franja completa', sum(f[-1] <= R for f in filas), 'adicionales')
    return [(k, y, g) for k, _, y, _, _, _, _, _, g in grupo if y < g]


def contrastar(casos, muestras):
    datos = {}
    for linea in muestras.read_text(encoding='utf-8').splitlines():
        if linea.startswith('sitios'):
            break
        k, H, i, a, p, l, b, q, unidos = map(int, linea.split())
        datos[k, H] = (i, a, p, l, b, q, unidos)
    print('k H grafo lado l mínimo visitas_con_multiplicidad')
    for k, H, g in casos:
        i, a, p, l, b, q, unidos = datos[k, H]
        assert not unidos
        if i == 0:
            assert b == 3 and p == 1
            lado, raiz, menor = 'y', l, q
        else:
            assert a == 3 and l == 0 and q == 1
            lado, raiz, menor = 'x', i, p
        assert 0 < raiz < k
        bajo, visitas = comprobar_trio(k, raiz, H, lado)
        assert bajo == menor
        print(k, H, g, lado, raiz, menor, visitas)


if __name__ == '__main__':
    p = ArgumentParser()
    for campo in ('primero', 'segundo', 'muestras', 'salida'):
        p.add_argument('--'+campo, type=Path, required=campo in ('primero', 'segundo'))
    for campo in ('altura', 'desde', 'hasta'):
        p.add_argument('--'+campo, type=int, required=True)
    a = p.parse_args()
    if not __debug__ or not 0 <= a.desde <= a.hasta or a.altura < 2:
        p.error('Activar comprobaciones y revisar los límites de los relojes.')
    filas = leer(a.primero, a.segundo, a.altura, a.desde, a.hasta)
    if a.salida:
        with a.salida.open('w', encoding='utf-8') as salida:
            casos = resumir(filas, a.altura, a.desde, a.hasta, salida)
    else:
        casos = resumir(filas, a.altura, a.desde, a.hasta, None)
    if a.muestras:
        contrastar(casos, a.muestras)
