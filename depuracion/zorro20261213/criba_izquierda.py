"""Partición por paridad, inventario binario y cotejo con el plazo 24."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

PLAZO = 20
CLASES = [(6, 21), (9, 303), (11, 682), (14, 4247), (17, 131070), (19, 233015), (6, 63)]


def clase(k):
    filas = [(i, r) for i, r in CLASES if k % 2**i == r]
    assert len(filas) == 1
    return filas[0]


def arbol(parar):
    # Al nivel i, k=r+2**i*t implica T**i(x)=a*t+b.
    ramas = [(0, 9, 2)]
    hojas = []
    for i in range(1, PLAZO+1):
        siguientes = []
        for r, a, b in ramas:
            for mitad in (0, 1):
                s, v = r+mitad*2**(i-1), b+mitad*a
                u, v = (3*a, (3*v+1)//2) if v % 2 else (a, v//2)
                for nombre, m, c in [('x', 9, 2), ('y', 81, 20)]:
                    if u % m or v % m != c:
                        continue
                    primero = int(s == 0)
                    if u <= m*2**i and u*primero+v < m*(2**i*primero+s)+c:
                        hojas.append((i, s, nombre, u, v))
                        break
                else:
                    assert (u % 9 == 0 and v % 9 != 2) or (
                        u >= 9*2**i and v >= 9*s+2 and
                        ((u % 81 == 0 and v % 81 != 20) or (u >= 81*2**i and v >= 81*s+20)))
                    if parar and (i, s) in CLASES:
                        if s != 63:
                            assert u >= 81*2**i and v > 81*s+20
                        hojas.append((i, s, 'excepcion', u, v))
                    else:
                        siguientes.append((s, u, v))
        ramas = siguientes
    assert sum(2**(PLAZO-i) for i, *_ in hojas)+len(ramas) == 2**PLAZO
    print('hojas', dict(Counter(t for _, _, t, _, _ in hojas)), 'restos', len(ramas))
    return hojas, sorted(r for r, _, _ in ramas)


def generar(destino):
    hojas, pendientes = arbol(True)
    assert not pendientes
    assert sorted((i, r) for i, r, t, _, _ in hojas if t == 'excepcion') == sorted(CLASES)
    _, restos = arbol(False)
    assert len(set(restos)) == len(restos) == 5385
    destino.write_text(''.join(f'{r}\n' for r in restos))
    print('restos', sha256(destino.read_bytes()).hexdigest())


def cotejar(archivos):
    restos, fechas, simultanea, salida = archivos
    sin_visita = {int(r) for r in restos.read_text().splitlines()}
    assert sorted(sin_visita) == arbol(False)[1]
    n = 2**PLAZO
    nuevos = {}
    for linea in simultanea.read_text().splitlines():
        k, x, y, directa = map(int, linea.split())
        assert n <= k < 2*n and k not in nuevos and (x or y)
        nuevos[k] = (x, y, directa)
    print('pendientes', len(nuevos), sha256(simultanea.read_bytes()).hexdigest())
    assert len(nuevos) == 108404
    izquierda = {k for k, (x, _, _) in nuevos.items() if x}
    dobles = {k for k in izquierda if nuevos[k][1]}
    conteo, solape = Counter(), Counter()
    faltan = set()
    with fechas.open() as f:
        for k, linea in zip(range(n, 2*n), f, strict=True):
            j = int(linea)
            assert 0 <= j <= PLAZO+1
            if j > PLAZO:
                faltan.add(k)
            assert (k in faltan) == (k % 9 != 2 and k % n in sin_visita)
            conteo[j] += 1
            if k in izquierda:
                solape[j] += 1
    assert izquierda <= faltan
    print('fechas', sha256(fechas.read_bytes()).hexdigest())
    print('i r restos sin_visita pendiente_x pendientes_ambos')
    cuentas = [Counter(map(clase, grupo)) for grupo in (sin_visita, faltan, izquierda, dobles)]
    for grupo in CLASES:
        print(*grupo, *(c[grupo] for c in cuentas))
    print('totales', len(sin_visita), len(faltan), len(izquierda), len(dobles))
    with salida.open('w') as f:
        for H in range(PLAZO+1):
            fila = dict(serie='filtro_izquierda', fecha='2026-12-16', indice=20, plazo=H,
                        total=n, formula=sum(v for j, v in conteo.items() if j > H),
                        copa=len(izquierda), ambas=sum(v for j, v in solape.items() if j > H))
            print(json.dumps(fila, separators=(',', ':')), file=f)


def main():
    p = ArgumentParser(description=__doc__)
    modo = p.add_mutually_exclusive_group(required=True)
    modo.add_argument('--generar', type=Path)
    modo.add_argument('--cotejar', type=Path, nargs=4,
                      metavar=('restos', 'fechas', 'simultanea', 'salida'))
    opciones = p.parse_args()
    if opciones.generar:
        generar(opciones.generar)
    else:
        cotejar(opciones.cotejar)


if __name__ == '__main__':
    main()
