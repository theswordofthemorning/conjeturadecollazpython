"""Cajas de primera fusión de vecinos con n impar y presupuesto de pasos 00."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
import json
from pathlib import Path

from capturar_20261213 import fila
from control_reinicios import avanzar, padres, paso

# d, K, C, h, n, posición del empalme, longitud del bucle expansivo, bucle contractivo.
LIBRES = [(1, 3, 89, 27, 27836411), (2, 2, 17, 18, 9979), (3, 2, 13, 17, 61179)]
FIJAS = [(1, 3, 89, 51, 1686862298660859, 9, 12, '1101110110001111110011110011100110011110010'),
         (2, 3, 53, 54, 7757714368744187, 18, 3, '11101010'),
         (3, 2, 35, 61, 1481179230610377467, 18, 3, '11101010'),
         (4, 2, 29, 53, 6048781308935163, 17, 3, '11011100'),
         (6, 2, 20, 61, 1957637460349311995, 28, 3, '11011100')]


def inversa(k_max, c_max, presupuesto):
    # d cuenta cuántos 00 quedan. Con presupuesto libre no se necesita el contador.
    lista = [(0, 0, 0)]
    estados = set(lista)
    for k, c, d in lista:
        previos = [(a, b, d) for a, b in padres(k, c)]
        if presupuesto is None or d < presupuesto:
            previos.append((k, 2*c, 0 if presupuesto is None else d+1))
        for a, b, g in previos:
            if (k_max and a > k_max) or (c_max and abs(b) > c_max):
                continue
            if (a and b % 3 == 0) or (not a and b < 2) or (a, b, g) in estados:
                continue
            estados.add((a, b, g))
            lista.append((a, b, g))
    return estados


def transiciones(k, c, d, alto, presupuesto):
    # Usar ambos bits del sitio bajo. Si k=0, ordenar por tamaño.
    for bit in (0, 1):
        x = 2*abs(c)+2+bit
        y = 3**k*x+c
        p, q = x % 2, k+y % 2
        a = abs(p-q)
        u, v = paso(x), paso(y)
        b = u-3**a*v if p > q else v-3**a*u if q > p else abs(u-v)
        if x % 2 or y % 2:
            assert (a, b) in avanzar(k, c)
        else:
            assert a == k and 2*b == c
        g = d-int(presupuesto is not None and x % 2 == y % 2 == 0)
        yield (a, b, g, alto == ((q, v) > (p, u))), Fraction(3**((y if alto else x) % 2), 2)


def cotejar_padres(estados, techo, presupuesto):
    # Cuando C es finito todo descenso k -> k-1 exige 3^(k-1) <= 3C
    # para k>=2. Enumerar los padres físicamente en lugar de invertir la ley.
    k = 1
    while 3**k <= 3*techo:
        k += 1
    cuentas = range(1 if presupuesto is None else presupuesto+1)
    for i in range(k+1):
        for c in range(-techo if i else 2, techo+1):
            if i and c % 3 == 0:
                continue
            for d in cuentas:
                for a, b, j, _ in (e for e, factor in transiciones(i, c, d, False, presupuesto)):
                    if (a, b, j) in estados:
                        assert (i, c, d) in estados


def excluir(k_max, c_max, presupuesto, pendiente):
    estados = inversa(k_max, c_max, presupuesto)
    if c_max:
        cotejar_padres(estados, c_max, presupuesto)
    activos = {(k, c, d, True): Fraction(3, 2) for k, c, d in estados if (k, c) == (1, -1)}
    if not pendiente:
        assert not activos
    cola = deque(activos)
    while cola:
        e = cola.popleft()
        for w, factor in transiciones(*e, presupuesto):
            s = activos[e]*factor
            if w[:3] not in estados or s < 1 or s <= activos.get(w, 0):
                continue
            assert w[:3] != (0, 0, 0) and s < 10
            activos[w] = s
            cola.append(w)
    # Cotejar la desigualdad de inducción sin usar el orden de actualización.
    for e, valor in activos.items():
        for w, factor in transiciones(*e, presupuesto):
            if w[:3] in estados and valor*factor >= 1:
                assert valor*factor <= activos[w]
    print('K C d F inversos activos máximo', k_max, c_max, presupuesto, int(pendiente),
          len(estados), len(activos), max(activos.values(), default=0))


def ruta(n, h):
    x, y = n, n+1
    p = q = d = 0
    for i in range(1, h+1):
        a, b = x % 2, y % 2
        p, q, d = p+a, q+b, d+int(a == b == 0)
        x, y = paso(x), paso(y)
        k = abs(p-q)
        c = x-3**k*y if p > q else y-3**k*x if q > p else abs(x-y)
        assert i == h or (x != y and (k or c > 1))
        yield (k, c, d, (p, x) > (q, y)), Fraction(3**p, 2**i), Fraction(3**q, 2**i), a
    assert p == q and x == y


def recuperar(palabra):
    # Levantar un bit de n en cada paso según la paridad del lado izquierdo.
    x, n, coeficiente = 0, 0, 1
    for i, a in enumerate(palabra):
        if x % 2 != int(a):
            n += 1 << i
            x += coeficiente
        coeficiente *= 3**(x % 2)
        x = paso(x)
    return n


def limites(camino):
    return (camino[-1][0][2], max(f[0][0] for f in camino), max(abs(f[0][1]) for f in camino))


def bandas(camino):
    assert min(f[1] for f in camino) >= 1 and min(f[2] for f in camino) >= Fraction(1, 4)
    assert max(max(f[1:3]) for f in camino) < 84


def prolongar(ficha, cantidad):
    d, k, c, h, n, j, l, baja = ficha
    camino = list(ruta(n, h))
    assert limites(camino) == (d, k, c)
    bandas(camino)
    assert n % (1 << j) >= 507
    palabra = ''.join(str(f[3]) for f in camino)
    assert recuperar(palabra) == n
    sube = palabra[j:j+l]
    factores = []
    for tramo in (sube, baja):
        nueva = palabra[:j]+tramo+palabra[j:]
        otro = list(ruta(recuperar(nueva), len(nueva)))
        assert limites(otro) == (d, k, c)
        assert otro[j-1][0] == otro[j+len(tramo)-1][0]
        assert otro[j-1][0][0] == 1 and not otro[j-1][0][-1]
        bucle = otro[j:j+len(tramo)]
        assert min(f[1] for f in bucle) >= (1 if tramo == sube else Fraction(3, 4))
        assert min(f[2] for f in bucle) >= Fraction(1, 4)
        assert max(max(f[1:3]) for f in bucle) < 84
        factor = Fraction(3**tramo.count('1'), 2**len(tramo))
        assert all(otro[j+len(tramo)-1][i] == otro[j-1][i]*factor for i in [1, 2])
        factores.append(factor)
    a, b = factores
    assert a**6 >= 2 and Fraction(9, 8) <= a < 2 and Fraction(1, 2) < b < 1
    print('d K C h j sube baja', d, k, c, h, j, sube, baja)
    w = 1
    letras = []
    for _ in range(cantidad):
        letras.append(sube if w < 2 else baja)
        w *= a if w < 2 else b
        assert 1 <= w < 4
    nueva = palabra[:j]+''.join(letras)+palabra[j:]
    r = recuperar(nueva)
    for origen in (r, r+(1 << len(nueva))):
        otro = list(ruta(origen, len(nueva)))
        assert limites(otro) == (d, k, c)
        assert min(f[1] for f in otro) >= 1 and min(f[2] for f in otro) >= Fraction(1, 4)
        assert max(max(f[1:3]) for f in otro) < 336
    print('añadidos plazo bits', cantidad, len(nueva), r.bit_length())


def medir(cantidad):
    for fila_limite in [(2, 0, 1, False), (0, 88, 1, False), (0, 16, 2, False),
                        (0, 12, None, False), (2, 0, 2, True), (0, 52, 2, True),
                        (0, 34, 3, True), (0, 28, 5, True), (0, 19, None, True)]:
        excluir(*fila_limite)
    for ficha in FIJAS:
        prolongar(ficha, cantidad)
    rutas = {}
    for d, k, c, h, n, *_ in LIBRES+FIJAS:
        caminos = list(ruta(n, h))
        assert limites(caminos) == (d, k, c)
        rutas[n] = caminos
        print('h r d K C primera pérdida F', h, n, d, k, c,
              next((i for i, f in enumerate(caminos, 1) if f[1] < 1), None))
    for techo in (13, 17, 20, 29, 35, 53, 89):
        datos = {n: (True, True) for n in rutas}
        for i in range(1, 62):
            for n, camino in rutas.items():
                if i <= len(camino):
                    e, s, _, _ = camino[i-1]
                    f, c = datos[n]
                    datos[n] = f and s >= 1, c and abs(e[1]) <= techo
            punto = fila('coste', techo, i, datos)
            punto['bits'] = 61
            yield punto


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bucles', type=int, choices=range(1, 101), required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    filas = list(medir(args.bucles))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
