"""Construye el invariante de Encierro.lean. El núcleo vuelve a probar el cierre."""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path

from control_cortes import abiertas
from control_coste import recuperar
from control_reinicios import paso


def arista(z, c, a):
    b = (a+c) % 2
    j = z+a-b
    if z == 0:
        doble = 3**b*c+b-3*a if j == 0 else c-1
    elif j == 0:
        doble = 3*c+1
    else:
        doble = 3**a*c+3**(j-1)*b-a
    assert doble % 2 == 0
    return j, doble//2


def techo(z):
    return 1417 if z == 0 else 4250


def hijos(z, c, x, y):
    for a in range(2):
        j, d = arista(z, c, a)
        # Dos impares de ventaja derecha darían v ≥ 9n en el paso mixto.
        u = max(500, 3**a*x//2)
        v = min(techo(j), (3**a*y+a+1)//2)
        if j >= 0 and u <= v:
            yield j, d, u, v, a


def prefijos(hasta, tabla):
    activos = [(1, 1, 500, 500, '')]
    for _ in range(hasta):
        nuevos = []
        for z, c, x, y, palabra in activos:
            for j, d, u, v, a in hijos(z, c, x, y):
                if tabla is not None and tapado(tabla, j, d, u, v):
                    continue
                nuevos.append((j, d, u, v, palabra+str(a)))
        activos = nuevos
        yield activos


def tapado(tabla, z, c, x, y):
    return c > 0 and (c >= 29 or z >= 5 or
                      any(u <= x and y <= v for u, v in tabla.get((z, c), [])))


def construir():
    # El margen de 20 une intervalos próximos para abaratar el certificado.
    # Sólo amplía el conjunto. La comprobación posterior decide si sirve.
    tabla, cola = {}, deque()

    def poner(z, c, x, y):
        if tapado(tabla, z, c, x, y):
            return
        assert c > 0
        bandas = []
        for u, v in sorted(tabla.get((z, c), [])+[[x, y]]):
            if not bandas or bandas[-1][1]+20 < u:
                bandas.append([u, v])
            else:
                bandas[-1][1] = max(bandas[-1][1], v)
        tabla[z, c] = bandas
        for u, v in bandas:
            if u <= x and y <= v:
                cola.append((z, c, u, v))

    for z in range(5, -1, -1):
        for c in range(1 if z == 5 else 29, 58):
            for j, d, u, v, _ in hijos(z, c, 500, techo(z)):
                poner(j, d, u, v)
    candidatos = list(prefijos(16, None))[-1]
    for z, c, x, y, palabra in candidatos:
        if palabra != '1101101101011011':
            poner(z, c, x, y)
    while cola:
        for j, d, u, v, _ in hijos(*cola.popleft()):
            poner(j, d, u, v)
    return tabla


def verificar(tabla):
    # Cotejo de las transiciones con valores físicos de las dos paridades.
    for z in range(6):
        for c in range(1, 60):
            for a in range(2):
                y = 2*c+200+(a+c) % 2
                x = 3**(z-1)*y-c if z else 200+a
                if z == 0:
                    y = 3*x+c
                assert x % 2 == a
                j, d = arista(z, c, a)
                assert j == z+x % 2-y % 2
                if j >= 0:
                    assert d == (3**(j-1)*paso(y)-paso(x) if j else paso(y)-3*paso(x))
            bandas = [(500, techo(z))] if z >= 5 or c >= 29 else tabla.get((z, c), [])
            for x, y in bandas:
                for j, d, u, v, _ in hijos(z, c, x, y):
                    assert tapado(tabla, j, d, u, v)
    print('Estados y franjas', len(tabla), sum(map(len, tabla.values())))
    capas = list(prefijos(22, tabla))
    print('Prefijos aún candidatos, pasos 1 a 22', *(len(v) for v in capas))
    for h in (16, 21):
        (z, c, _, _, w), = capas[h-1]
        n = recuperar(w)
        print('Paso, resto, palabra, z, c', h, n, w, z, c)
        assert n == (23547 if h == 16 else 1989627)
    restos, _ = abiertas()
    hojas = [r for r in restos if r % 65536 == 23547]
    assert len(hojas) == 5
    print('Restos pendientes de Ratón en el prefijo', *hojas)


def fuente(tabla):
    lineas = [
        '/- Intervalos cerrados para 500x/n. Generado por control_franjas.py. -/',
        'namespace Franjas',
        'abbrev Banda := Nat × Nat',
        'def tabla (z c : Nat) : List Banda :=',
        '  if 29 ≤ c || 5 ≤ z then [(500, if z = 0 then 1417 else 4250)] else',
        '  match z with']
    for z in range(5):
        lineas.append(f'  | {z} => match c with')
        for c in range(1, 29):
            if (z, c) in tabla:
                lista = ', '.join(f'({u}, {v})' for u, v in tabla[z, c])
                lineas.append(f'    | {c} => [{lista}]')
        lineas.append('    | _ => []')
    return '\n'.join(lineas+['  | _ => []', 'end Franjas', ''])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    tabla = construir()
    verificar(tabla)
    args.salida.write_text(fuente(tabla), encoding='utf-8')
