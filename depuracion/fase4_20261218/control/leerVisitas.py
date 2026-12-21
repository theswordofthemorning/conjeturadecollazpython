"""Cruza los dos relojes, los niveles de elevación y la unión F4-222."""
from argparse import ArgumentParser
from csv import DictReader, DictWriter
from pathlib import Path


def leer(ruta):
    with ruta.open(encoding='utf-8') as f:
        return [{k: int(v) for k, v in a.items()} for a in DictReader(f)]


def paso(x):
    return (3*x+1 if x % 2 else x)//2


def camino(x, n):
    ruta, pesos = [x], [0]
    for i in range(n):
        pesos.append(pesos[-1]+ruta[-1] % 2)
        ruta.append(paso(ruta[-1]))
    return ruta, pesos


def columna(r, t, g, b):
    # Invertir directamente la progresión. Cuando se necesita un trito,
    # sólo se conserva la rama que contiene el parámetro examinado.
    ruta, pesos = camino(3**g*(r+1)-1, 16)
    w = pesos[-1]+g
    escala = 589824

    def visitar(z, c, u, m):
        if z < r+escala*u and c <= escala*m:
            return True
        if c == 0:
            raise ArithmeticError
        # Quedan tantas divisiones por tres como en c y en 3^b/m.
        restante = c*(3**b//m)
        multiplicador = restante & -restante
        minimo = multiplicador << exponentes[restante//multiplicador]
        if minimo > escala*3**b:
            return False
        if c % 3:
            if m < 3**b:
                i = t//m % 3
                if (z+i*c) % 3 == 2 and visitar((2*(z+i*c)-1)//3, 2*c,
                                                u+i*m, 3*m):
                    return True
        elif z % 3 == 2 and visitar((2*z-1)//3, 2*c//3, u, m):
            return True
        return visitar(2*z, 2*c, u, m)

    exponentes = {3**i: i for i in range(w+3+b)}
    return visitar(ruta[-1], 3**(w+2), 0, 1)


def distancia(x, final, peso):
    # Invertir los 34 pasos, reteniendo sólo los pesos viables.
    def menor_d(z, k, p):
        if p == 0:
            y = z << k
            return x-y if y < x else x
        if z % 3 == 0:
            return x
        inicial = 1 if z % 3 == 2 else 2
        return min((menor_d(((z << i)-1)//3, k-i, p-1)
                    for i in range(inicial, k-p+2, 2)), default=x)
    d = menor_d(final, 34, peso)
    return d if d < x else 0


def verificar(t, a, b, tope):
    for k in ('padre', 't', 'altura', 'vecino', 'j', 'j0', 'j14'):
        assert a[k] == b[k]
    assert (t['padre'], t['t']) == (a['padre'], a['t'])
    r, u, x = a['padre'], a['t'], t['origen']
    assert x == r+589824*u
    ruta, pesos = camino(x, 389)
    assert min(ruta) == x
    assert distancia(x, ruta[34], pesos[34]) == a['distancia34']
    exponente = 0
    if pesos[16] == 16:
        for h in range(1, 16, 2):
            ys, ws = camino(x+1-2**h, 49)
            if (ys[-1], ws[-1]) == (ruta[49], pesos[49]):
                exponente = h
                break
        anterior = columna(r, u, 0, 14) or columna(r, u, 1, 14)
    else:
        anterior = columna(r, u, 0, 12)
    assert exponente == a['exponente49'] and int(anterior) == b['columna']
    for sufijo, nivel in (('', None), ('0', 0), ('14', 14)):
        j, d, p, y = (a[k+sufijo] for k in ('j', 'd', 'p', 'y'))
        if j < 0:
            assert (j, d, p, y) == (-1, -1, -1, 0)
            continue
        assert 0 < y < x and 0 <= j <= 389 and 0 < d <= tope
        ys, ws = camino(y, d)
        assert (ys[-1], ws[-1]) == (ruta[j], p)
        w = pesos[j]
        assert 2**d*3**w <= 2**j*3**p
        if nivel is not None:
            assert p <= w+2+nivel
            # La celda completa que depende sólo de la fecha j.
            k = max(16, j)
            c = 2**(d+k-j)*3**(w+2+nivel-p)
            assert c <= 2**k*3**(2+nivel)
    assert (390 if a['j'] < 0 else a['j']) <= (390 if a['j14'] < 0 else a['j14'])
    assert (390 if a['j14'] < 0 else a['j14']) <= (390 if a['j0'] < 0 else a['j0'])
    antes = int(a['altura'] > 0 or a['vecino'] > 0 or
                a['distancia34'] > 0 or a['exponente49'] > 0)
    a.update(columna=b['columna'], antes0=antes, antes14=antes | b['columna'],
             nueva0=(1-antes)*int(a['j0'] >= 0),
             nueva14=(1-antes)*(1-b['columna'])*int(a['j14'] >= 0))


def main(args):
    datos, uno, dos = [leer(ruta) for ruta in (args.minimos, args.uno, args.dos)]
    assert len(datos) == len(uno) == len(dos) == len(set(a['padre'] for a in datos)) == 6800
    for i in range(1, 390):
        assert 3**(4961*i//7863) < 2**i < 3**(4961*i//7863+1)
    for t, a, b in zip(datos, uno, dos):
        verificar(t, a, b, args.tope)
    with args.salida.open('w', encoding='utf-8', newline='') as f:
        tabla = DictWriter(f, fieldnames=list(uno[0]), lineterminator='\n')
        tabla.writeheader()
        tabla.writerows(uno)
    print('Mínimos, fecha del origen, tope del socio', len(uno), 389, args.tope)
    for k in ('j', 'j0', 'j14'):
        print('Citas', k, sum(a[k] >= 0 for a in uno))
    for k in ('columna', 'antes0', 'antes14', 'nueva0', 'nueva14'):
        print(k, sum(a[k] for a in uno))
    for nivel in ('0', '14'):
        restantes = [t for t, a in zip(datos, uno) if not a['antes'+nivel] and a['j'+nivel] < 0]
        print('Sin cubrir, mínimo y máximo t', nivel, len(restantes),
              min((t['t'], t['padre']) for t in restantes),
              max((t['t'], t['padre']) for t in restantes))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for nombre in ('minimos', 'uno', 'dos', 'salida'):
        parser.add_argument('--'+nombre, type=Path, required=True)
    parser.add_argument('--tope', type=int, required=True)
    main(parser.parse_args())
