"""Cotejar los plazos de la racha inicial de y, los bordes y los pendientes."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from control_coste_acceso import avance, preimagenes
from control_fechas_grafo import prefijo


def visitantes(k, z, J, incluir_x):
    # Inversión completa a fechas individuales, sin usar las familias.
    nivel = [z]
    for j in range(J+1):
        for a in nivel:
            if ((a % 9 == 2 and a < 9*(k+incluir_x)+2) or
                    (a % 81 == 20 and a < 81*k+20)):
                yield a, j
        if j < J:
            nivel = [b for a in nivel if a % 3 for b in preimagenes(a)]


def tabla():
    # Reconstruir todos los m por la recurrencia inversa, sin relajar w>=6.
    formas = [{1}]
    for w in range(1, 11):
        opciones = set()
        for m in formas[-1]:
            t = 2*m
            while t not in opciones:
                opciones.add(t)
                if (2*t+1) % 3:
                    break
                t = (2*t+1)//3
        assert min(opciones) >= 2 and max(opciones) == 2**w
        formas.append(opciones)
    filas = []
    total = 0
    for D in range(15):
        for b in range(21*2**D//81):
            total += 1
            p = list(prefijo(b, D))
            w = sum(z % 2 for z in p[:-1])-4
            if w > 0 and 21*3**w-p[-1] in formas[w]:
                filas.append((D, b, w, 21*3**w-p[-1]))
    assert all((w == 1 and m == 2 and D >= 12 and (D != 12 or b == 1025)) or
               (w == 2 and m == 4 and D == 14 and b in (4153, 4155))
               for D, b, w, m in filas)
    assert {(D, b) for D, b, w, m in filas if w == 2 or D == 12} == {
        (12, 1025), (14, 4153), (14, 4155)}
    print('tabla D,b', total, 'admisibles por D,w',
          sorted(Counter((D, w) for D, b, w, m in filas).items()))
    assert [(b, d, z) for b in range(20) for d, z in enumerate(prefijo(b, 28))
            if z >= 60] == [(15, 4, 80)]


def peso():
    # Valor mínimo de x suficiente según el margen general, por fecha y peso.
    minimo, i, w = max((Fraction(3**w*(36+1296*(i-w)), 2**i-108*3**w), i, w)
                       for i in range(32) for w in range(i+1) if 108*3**w < 2**i)
    assert 9*509+2 < minimo <= 9*510+2
    print('máximo del umbral para x, i, w', minimo, i, w)
    excepciones = []
    for k in range(1, 510):
        x = 9*k+2
        w = 0
        for i, z in enumerate(prefijo(9*x+2, 31)):
            if 108*3**w < 2**i:
                assert 12*(z+1) <= x+12*(i-w)
                if 12*(z+1) > x:
                    excepciones.append((k, i, w, z))
                break
            assert 12*(z+1) > x
            w += z % 2
    assert excepciones == [(1, 18, 7, 1), (14, 18, 7, 10), (18, 10, 2, 13), (42, 29, 14, 31)]
    print('primer cruce sin corte real k i w z', excepciones)


def bordes():
    peso()
    tabla()
    for k in range(1, 27*16+1):
        contactos = [(a, i, j) for i, z in enumerate(prefijo(81*k+20, 4))
                     for a, j in visitantes(k, z, 4, False)]
        esperados = [(81*(16*(k//27)+7)+20, 0, 4)] if k % 27 == 12 else []
        assert contactos == esperados
    print('cuatro pasos, índices cotejados', 27*16)
    for i, n, D, b in [(1, 10, 12, 1025), (1, 11, 12, 1025),
                       (2, 14, 14, 4153), (2, 14, 14, 4155)]:
        M, P = 3**(n+4), 2**(n+D)
        r = ((21*3**n-2**n*(b+1))*pow(P, -1, M)) % M
        s, resto = divmod(P*r+2**n*(b+1)-21*3**n, M)
        assert not resto and 0 <= s < r < M
        u = next(t for t in range(2**i) if (81*(r+M*t)+21) % 2**i == 0)
        print('i d M r s primer_u', i, n+D, M, r, s, u)
        for t in (u, u+2**i, u+2**(i+120)):
            k, l = r+M*t, s+P*t
            y, A = 81*k+20, 81*l+20
            p = list(prefijo(y, i))
            q = list(prefijo(A, i+n+D))
            assert l < k and all(z % 2 for z in p[:-1])
            assert all(z % 2 for z in q[:n]) and q[n] == b+2**D*k
            assert [j for j, z in enumerate(p) if q[n+D+j] == z] == [i]
            if t == u:
                hits = [(a, j, v) for v, z in enumerate(p)
                        for a, j in visitantes(k, z, i+n+D, True)]
                assert (A, n+D+i, i) in hits
                print('primera pareja k l, visitas en la racha', k, l, hits)


def huella(ruta):
    return sha256(ruta.read_bytes()).hexdigest()


def contar(simultanea, ausentes, salida):
    H = 24
    esperado = set()
    derechos = set()
    for fila in simultanea.read_text().splitlines():
        k, x, y, directa = map(int, fila.split())
        if y and not directa:
            esperado.add(k)
            if not x:
                derechos.add(k)
    print('simultánea', huella(simultanea))
    print('sin contacto ni reunión', huella(ausentes))
    datos = [tuple(map(int, fila.split())) for fila in ausentes.read_text().splitlines()]
    assert len(datos) == len(esperado) == 107762 and len(derechos) == 107524
    assert {k for k, s, j in datos} == esperado
    mod3, fechas, rachas = Counter(), Counter(), Counter()
    consultas_corte = 0
    for k, s, j in datos:
        assert j == H+1 and 2**20 <= k < 2**21 and k % 27 != 12
        z = 81*k+20
        assert s == ((z+1) & (-z-1)).bit_length()-1
        w = 0
        for i in range(H+1):
            assert 12*(z+1) > 9*k+2
            if 108*3**w < 2**i:
                consultas_corte += 1
            if k in derechos and z % 3 == 2:
                mod3[i] += 1
                if i == 0 or i >= s+2:
                    fechas[i] += 1
            w += z % 2
            z = avance(z)
        if k in derechos:
            rachas[s] += 1
    assert sum(mod3.values())-sum(fechas.values()) == sum(s*n for s, n in rachas.items())
    print('fechas que pasan la condición de peso en los 107762', consultas_corte)
    print('derechos', len(derechos), 'distribución s', sorted(rachas.items()))
    print('fechas totales, mod3, tras filtro', (H+1)*len(derechos),
          sum(mod3.values()), sum(fechas.values()))
    with salida.open('w') as archivo:
        for i in range(H+1):
            fila = dict(serie='racha_interior', fecha='2026-12-16', indice=20,
                        plazo=i, total=len(derechos), formula=mod3[i],
                        copa=fechas[i], ambas=fechas[i])
            print(json.dumps(fila, separators=(',', ':')), file=archivo)
    print('cruce', huella(salida))


def main():
    p = ArgumentParser(description=__doc__)
    modo = p.add_mutually_exclusive_group(required=True)
    modo.add_argument('--bordes', action='store_true')
    modo.add_argument('--contar', type=Path, nargs=3, metavar=('simultanea', 'ausentes', 'salida'))
    opciones = p.parse_args()
    if opciones.bordes:
        bordes()
    else:
        contar(*opciones.contar)


if __name__ == '__main__':
    main()
