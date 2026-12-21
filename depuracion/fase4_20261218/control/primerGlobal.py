"""Mínimos de espera y de orden en progresiones con un número fijo de bits."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import escribir
from intervaloVisita import salto, visita
from ventanaBandas import recorrer

UNO, DOS, TRES = 1200991791, 1827397567, 2788008987
PILOTO = 217740015
ALTURA = 378


def altas(ruta, tope, D):
    tabla = {}
    for linea in ruta.read_text().splitlines():
        x, z, w = map(int, linea.split())
        assert x not in tabla and 1 <= x <= tope
        assert salto(x, ALTURA) == (z, w)
        u, p = x, 0
        for i in range(1, D+1):
            bit = u & 1
            p += bit
            u = (u+bit*(2*u+1)) >> 1
            if 3**p < 1 << i:
                break
        else:
            raise ValueError('No se agotó la altura en el plazo fijado')
        assert i > ALTURA and u < x
        tabla[x] = z, w, i, u, p
    return tabla


def bajos(D):
    # Verificar con potencias el uso de la recta del segundo programa.
    m = 0
    for i in range(1, D+1):
        w = 4961*i//7863
        a = 3**w
        assert a < 2**i < 3*a
        m = max(m, (i*a)//(2**i-a)+1)
    mayor = 0
    for x in range(2, m):
        y = x
        for j in range(1, ALTURA+1):
            y = ((3*y+1) if y % 2 else y)//2
            if y < x:
                break
        else:
            raise ValueError(x)
        mayor = max(mayor, j)
    return m, mayor


def candidatas(x, z, w, j, D):
    """En el inicio natural. El menor reloj de un pase tiene precio alto en todo prefijo."""
    if z < x:
        return [(0, 0, z, 0, 1)]
    assert 3**w > 2**j
    salida = []
    p, b = 0, 1 << j
    for d in range(1, D):
        a = 3**w << d
        while b < a:
            p += 1
            b *= 3
        # Excluir visitas físicas sin precio en la misma ventana temporal.
        c = b//3
        assert p >= 1 and c < a and c*(x+d) < a*x
        if p > d or 2*b > 3*a:
            continue
        lo = max(1, (z << d)//3**p-d)
        hi = (((z+1) << d)-1)//3**p
        for y in range(lo | 1, hi+1, 2):
            if a == b and y >= x:
                continue
            v, g, m = y, 1, 0
            for i in range(1, d+1):
                if v & 1:
                    g *= 3
                    m += 1
                    v = (3*v+1)//2
                else:
                    v //= 2
                if g < 1 << i:
                    break
            else:
                h = m-p
                if h >= 0:
                    e = 3**h*(z+1)-v
                    if 1 <= e <= 1 << h:
                        salida.append((p, d, y, h, e))
    return salida


def cruzar(x, j, B, D):
    z, w = salto(x, j)
    techo = (((z+1) << j)-1)//3**w
    assert techo <= B and 0 < w <= D
    hallados = candidatas(x, z, w, j, D)
    # Separar la visita al sitio exacto de las visitas a bandas auxiliares.
    fisica = visita(x, z, D-1)
    bandas = recorrer(x, z, w, j, D-w, 12)
    directos = [f for f in hallados if f[3] == 0]
    assert bool(directos) == (fisica is not None), (x, j, directos, fisica)
    assert bool(hallados) == (bandas is not None), (x, j, hallados, bandas)
    if fisica is not None:
        p, d, y = fisica
        assert 0 < y < x and salto(y, d) == (z, p)
    if bandas is not None:
        p, d, h, M, y = bandas
        assert salto(y, d) == (3**h*(z+1)-M, p+h)
        assert ((3**w << d) < (3**p << j) or
                ((3**w << d) == (3**p << j) and y < x))
    return (x, j, z, w, techo, int(not hallados),
            *(fisica or (-1, -1, 0)), *(bandas or (-1, -1, -1, -1, 0)))


def elevacion(x, j, y, d):
    z, w = salto(x, j)
    v, p = salto(y, d)
    assert z == v and w >= p and 0 < y < x and (3**(w-p) << d) < 2**j
    return x, j, y, d, z, w, p


def ejecutar(op):
    B, D = op.tope, op.plazo
    assert D == 448 and B == 2788009000
    a, b = (altas(r, B, D) for r in (op.pesos, op.sitios))
    assert a == b and len(a) == 8
    m, mayor = bajos(D)
    print('Corte de los pequeños', m, 'máximo primer descenso', mayor)
    escribir(op.salida/'alturas.csv', 'x z378 w378 perdida z w',
             [(x, *a[x]) for x in sorted(a)])
    pruebas = [(PILOTO, 378), (UNO, 389), (UNO, 396), (UNO, 397),
               (DOS, 430), (DOS, 431), (DOS, 432), (DOS, 433),
               (TRES, 440), (TRES, 441), (TRES, 442)]
    filas = [cruzar(x, j, B, D) for x, j in pruebas]
    escribir(op.salida/'bandas.csv',
             'x j z w techo S p_directo d_directo y_directo p d h M y', filas)
    directos = {(f[0], f[1]): f[8] for f in filas}
    libres = {(f[0], f[1]) for f in filas if f[5]}
    assert libres == {(UNO, 389), (UNO, 396), (DOS, 430), (TRES, 440)}
    for x, h in [(UNO, 397), (DOS, 433), (TRES, 442)]:
        assert directos[x, h-1] == 0 and directos[x, h] > 0

    citas = [elevacion(PILOTO, 378, 197832815, 26),
             elevacion(UNO, 397, 945984843, 2),
             elevacion(DOS, 433, 1478929456, 0),
             elevacion(TRES, 442, 2141780175, 1)]
    # La clase del segundo origen en fecha 431 según los dos bits siguientes.
    for q in range(4):
        x = DOS+(q << 431)
        y = 1729213167 + ((3**258*(q//2)) << 23)
        if q & 1:
            citas.append(elevacion(x, 432, salto(x, 432)[0], 0))
        elif q == 0:
            assert citas[2][0] == x
        else:
            citas.append(elevacion(x, 433, y, 24))
    escribir(op.salida/'citas.csv', 'x j y d z w p', citas)
    # Descartes comunes a todos los módulos impares adicionales.
    H = {PILOTO: 378, UNO: 397, DOS: 433, TRES: 442}
    familias = dict(H)
    familias[DOS] = 431
    tramos = []
    for j in range(378, 441):
        fisico = min(x for x, (_, _, i, _, _) in a.items() if min(i, H.get(x, D)) > j)
        familia = min(x for x, (_, _, i, _, _) in a.items() if min(i, familias.get(x, D)) > j)
        assert fisico in (UNO, DOS, TRES)
        assert any(x == familia and k >= j for x, k in libres)
        if tramos and tramos[-1][2:] == (fisico, familia):
            tramos[-1] = (tramos[-1][0], j, fisico, familia)
        else:
            tramos.append((j, j, fisico, familia))
    escribir(op.salida/'minimos.csv', 'desde hasta entero progresion', tramos)
    print('Franjas', tramos)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('pesos', 'sitios', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    p.add_argument('--tope', type=int, required=True)
    p.add_argument('--plazo', type=int, required=True)
    ejecutar(p.parse_args())
