"""Cotejo de la regla de primera fecha con trayectorias y potencias enteras."""
import argparse
import ast
from pathlib import Path


def primera_fecha(d):
    assert d >= 5
    # El candidato inicial cumple 4^r > 2^(d-3) 3^r. Se evita todo logaritmo.
    bajo = 0
    alto = 3*d
    while alto-bajo > 1:
        medio = (bajo+alto)//2
        if (3**medio << (d-3)) < 1 << (2*medio):
            alto = medio
        else:
            bajo = medio
    assert (3**bajo << (d-3)) >= 1 << (2*bajo)
    assert (3**alto << (d-3)) < 1 << (2*alto)
    return 2*alto-d


def control_trayectorias(hasta, plazo):
    fechas = {}
    sin_llegar = []
    for b in range(1, hasta+1):
        u = (9**b-1)//8
        x, q, t = u, 2*b, 0
        while x != 1 and t < plazo:
            if x & 1:
                x = 3*x+1
                q += 1
            x >>= 1
            t += 1
        if x != 1:
            sin_llegar.append(b)
            continue
        d = 2*q-t
        if b == 1:
            assert (d, t) == (4, 0)
        else:
            assert d >= 5 and 3**q < 8 << t and 3*(1 << t) < 4*u*3**(q-2*b)
            assert t == primera_fecha(d)
        assert fechas.setdefault(d, t) == t
    ordenadas = sorted(fechas.items())
    for (_, t), (_, u) in zip(ordenadas, ordenadas[1:]):
        assert t+3 <= u
    print(f'Índices 1…{hasta}, plazo {plazo}, sin llegada observada {len(sin_llegar)}.')
    print(f'Defectos distintos {len(fechas)}, último par {ordenadas[-1]}.')


def control_muestras(archivo):
    lineas = archivo.read_text().splitlines()
    frecuencias = ast.literal_eval(lineas[4].split('frecuencias ')[1])
    clases = sum(c for _, c in frecuencias)
    indices = sum(n*c for n, c in frecuencias)
    assert lineas[1] == f'Índices cubiertos {indices}, clases no vacías {clases}.'
    for linea in lineas[6:]:
        titulo, texto = linea.split(', pares (b, primera visita) ')
        d = int(titulo[2:])
        pares = ast.literal_eval(texto)
        assert [b for b, _ in pares] == sorted({b for b, _ in pares})
        fecha = primera_fecha(d) if d >= 5 else 0
        assert all(t == fecha and 4*b+13 <= 5*d for b, t in pares)
        if d == 14256:
            assert len(pares) == 104 and pares[0][0] == 3547 and pares[-1][0] == 3671
            assert (3557, fecha) not in pares
        print(f'D={d}, pares revisados {len(pares)}, fecha calculada {fecha}.')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--hasta', type=int, required=True)
    lector.add_argument('--plazo', type=int, required=True)
    lector.add_argument('--muestras', type=Path, required=True)
    opciones = lector.parse_args()
    assert opciones.hasta >= 1 and opciones.plazo >= 0
    assert 3**190537 < 2**301994
    cota = 3+79080*(2**35+3)//190537
    assert cota == 14260579892
    print(f'Corte por la comparación de potencias {cota}.')
    control_trayectorias(opciones.hasta, opciones.plazo)
    control_muestras(opciones.muestras)


if __name__ == '__main__':
    principal()
