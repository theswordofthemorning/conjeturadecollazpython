"""Primeras visitas de U y separación de relojes. Sólo comparaciones enteras."""
import argparse
from collections import defaultdict
from math import gcd


def reconstruir(b, y, t, bits):
    x = y
    for j in range(t):
        assert j == 0 or x != y
        if (bits >> j) & 1:
            x, resto = divmod(2*x-1, 3)
            assert resto == 0 and x % 2 == 1
        else:
            x *= 2
    assert not t or x != y
    assert 8*x+1 == 9**b


def trayectorias(hasta, plazo, sitios, umbral):
    llegadas = {y: [] for y in sitios}
    cruces = defaultdict(list)
    u = 0
    for b in range(1, hasta+1):
        u = 9*u+1
        x, bits = u, 0
        pendientes = set(sitios)
        cruzado = x < umbral
        for t in range(plazo+1):
            if x in pendientes:
                reconstruir(b, x, t, bits)
                llegadas[x].append((t, b, bits))
                pendientes.remove(x)
            if not cruzado and x < umbral:
                assert 2*x >= umbral
                cruzado = True
                q = 2*b+bits.bit_count()
                num, den = (8*x+1) << t, 3**q
                assert num >= den
                cruces[x].append((t, b, num, den))
            if x == 1:
                # Se siguen las entradas del ciclo que aún pueden ser nuevas.
                if 2 in pendientes and t < plazo:
                    reconstruir(b, 2, t+1, (bits << 1)+1)
                    llegadas[2].append((t+1, b, (bits << 1)+1))
                break
            if x & 1:
                bits = (bits << 1)+1
                x = (3*x+1) >> 1
            else:
                bits <<= 1
                x >>= 1
    return llegadas, cruces


def cortes(bits, t, ns):
    puestos = {}
    n = 0
    while bits and n < max(ns):
        n += 1
        puestos[n] = (bits & -bits).bit_length()
        bits &= bits-1
    # Si no hay n discrepancias en todos los t pasos, sólo queda excluir t.
    return [puestos.get(j, t+1) for j in ns]


def cotejar_par(b, c, y, t, u, ns):
    # Segundo cálculo. Comparar posiciones en listas, sin empaquetar la palabra.
    def entradas(i, largo):
        x = (9**i-1)//8
        lista = []
        for _ in range(largo):
            assert x != y
            lista.append(x)
            x = (3*x+1)//2 if x % 2 else x//2
        assert x == y
        return lista[::-1]
    a, z = entradas(b, t), entradas(c, u)
    diferencias = [r for r in range(1, t+1) if a[r-1] % 2 != z[r-1] % 2]
    if diferencias:
        r = diferencias[0]
        assert a[:r-1] == z[:r-1] and a[r-1] != z[r-1]
    else:
        assert a == z[:t]
    return [diferencias[n-1] if n <= len(diferencias) else t+1 for n in ns]


def contar_pares(y, llegadas, distancia, ns, cotejo):
    filas = sorted(llegadas)
    maximos = [(0, None)]*len(ns)
    pares = 0
    for i, (t, b, a) in enumerate(filas):
        for j in range(i+1, len(filas)):
            u, c, z = filas[j]
            if t == u:
                continue
            if u > t+distancia:
                break
            pares += 1
            ds = cortes((a ^ z) & ((1 << t)-1), t, ns)
            if max(b, c) <= cotejo:
                assert ds == cotejar_par(b, c, y, t, u, ns)
            for indice, d in enumerate(ds):
                if maximos[indice][0] < d:
                    maximos[indice] = d, (b, c, t, u)
    print(f'y={y}, visitas {len(filas)}, fechas {len({p[0] for p in filas})}, pares {pares}.')
    for i, n in enumerate(ns):
        d, par = maximos[i]
        if par is not None:
            b, c, t, u = par
            assert d == cotejar_par(b, c, y, t, u, ns)[i]
            print(f'  n={n}, mínimo k={d}, testigo (b,c,t,u)={par}.')


def empaquetar(cruces, p, q):
    # Para 0<d<q, el determinante separa d log_3(2) de todo entero por 1/(2q).
    assert gcd(p, q) == 1 and 3**(2*q*p-1) < 2**(2*q*q) < 3**(2*q*p+1)
    bloques = defaultdict(dict)
    for z, filas in cruces.items():
        for t, b, num, den in filas:
            clave = (z, t//q)
            anterior = bloques[clave].setdefault(t, (num, den))
            assert num*anterior[1] == den*anterior[0]
    mayor = 0
    for fechas in bloques.values():
        muestras = list(fechas.values())
        mayor = max(mayor, len(muestras))
        alto, bajo = 1, 1
        for i, (a, b) in enumerate(muestras):
            if a*bajo > b*alto:
                alto, bajo = a, b
            for c, d in muestras[:i]:
                x, y = sorted((a*d, b*c))
                assert 2*q*(y-x) > x
        assert (len(muestras)-1)*bajo <= 2*q*(alto-bajo)
    print(f'Cruces bajo el umbral {sum(map(len, cruces.values()))}, sitios {len(cruces)}.')
    print(f'Bloques por sitio {len(bloques)}, máximo de fechas por bloque de {q} pasos {mayor}.')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    for nombre in ('hasta', 'plazo', 'distancia', 'umbral', 'cotejo'):
        lector.add_argument('--'+nombre, type=int, required=True)
    lector.add_argument('--sitios', type=int, nargs='+', required=True)
    lector.add_argument('--cantidades', type=int, nargs='+', required=True)
    lector.add_argument('--fraccion', type=int, nargs=2, required=True)
    op = lector.parse_args()
    assert 0 <= op.cotejo <= op.hasta and op.plazo >= 0 and op.distancia > 0
    assert op.umbral > 2 and min(op.sitios+op.cantidades+op.fraccion) > 0
    llegadas, cruces = trayectorias(op.hasta, op.plazo, op.sitios, op.umbral)
    print(f'Índices 1…{op.hasta}, plazo {op.plazo}, desfases 1…{op.distancia}, umbral {op.umbral}.')
    for y, filas in llegadas.items():
        contar_pares(y, filas, op.distancia, op.cantidades, op.cotejo)
    empaquetar(cruces, *op.fraccion)


if __name__ == '__main__':
    principal()
