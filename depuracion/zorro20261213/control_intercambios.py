"""Compara el cálculo directo del par con las dos fórmulas de intercambio."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from capturar_20261213 import fila

# longitud, resto, término constante y pendiente del extremo menor tras volver
FILAS = [(6, 56, 8, 9), (7, 108, 23, 27)]


def paso(x):
    if x % 2:
        return (3*x+1)//2
    return x//2


def primeros():
    # Dos representantes por clase determinan las dos funciones afines.
    # Se exige la identidad en toda la clase y se detiene en la primera.
    pendientes = {0}
    vueltas = []
    for h in range(1, 8):
        nuevos = set()
        for r in sorted(pendientes):
            m = max(4, 2**h)
            a, b = (r if r else m), (r if r else m)+m
            c, d = 3*a+2, 3*b+2
            for _ in range(h):
                a, b, c, d = map(paso, (a, b, c, d))
            if (a, b) == (3*c+2, 3*d+2):
                assert r > 0
                vueltas.append((h, r, c, d-c))
            else:
                assert (c,d) not in [(a,b), (3*a+2,3*b+2)]
                nuevos.update((r, r+m))
        pendientes = nuevos if h >= 2 else {0}
    assert vueltas == FILAS
    print('Primeros intercambios desde múltiplos de cuatro', vueltas)


def directo(x, l, h):
    a, b = x, 3*x+2
    for _ in range(l):
        a, b = paso(a), paso(b)
    assert a == 3*b+2
    tiempo = l
    while tiempo < h and b % 2:
        a, b = paso(a), paso(b)
        tiempo += 1
    formula = tiempo < h and b < x
    copa = tiempo+2 <= h and paso(paso(a)) == paso(paso(b))
    return formula, copa


def reglas(t, l, u, p, h):
    y = u+p*t
    s = ((y+1) & -(y+1)).bit_length()-1
    v = 3**s*((y+1) >> s)-1
    return l+s < h and l+s < 11, l+s+2 <= h and v % 4 == 2


def frontera(l, r, u, p, maximo):
    # Construcción por congruencia y comprobación física de ambos lados.
    for s in range(11-l, maximo+1):
        m = 1 << (s+2)
        par = []
        for residuo in (1, 3):
            t = ((residuo << s) - (u+1))*pow(p, -1, m) % m
            x = r+(t << l)
            f, c = directo(x, l, l+s+2)
            assert not f
            par.append((x, c))
        (x, a), (y, b) = par
        assert abs(x-y) == 1 << (l+s+1) and a != b
    print('Intercambio', l, 'parejas con veredictos distintos', maximo+l-10)


def control(hasta, maximo):
    primeros()
    quedan = [x for x in range(0, 2048, 4)
              if (x%64 != 56 or x == 2040) and (x%128 != 108 or x == 1132)]
    assert len(quedan) == 466
    print('Quedan', len(quedan), 'de 512, incluidos 0, 1132 y 2040')
    for n, corte in [(39423, 16), (52223, 16), (59135, 16), (244735, 18)]:
        t = ((n+1) & -(n+1)).bit_length()-1
        x = 3**(t-1)*((n+1) >> t)-1
        l, r, u, p = next(f for f in FILAS if x % (1 << f[0]) == f[1])
        y = u+p*(x >> l)
        centro, vecino, cuarto = n, (n-1)//2, (n-3)//4
        for _ in range(t+l-2):
            cuarto = paso(cuarto)
        for _ in range(t+l-1):
            vecino = paso(vecino)
        for _ in range(t+l):
            centro = paso(centro)
        assert vecino == cuarto == 3*y+2 and centro == y
        print('Origen', n, 't', t, 'intercambio', l, 'llegada', t+l, 'corte', corte, 'y', y)
    for fila_inicial in FILAS:
        frontera(*fila_inicial, maximo)
    print('L h total F C F∩C C−I huecos suma')
    for l, r, u, p in FILAS:
        for h in range(8, hasta+1):
            datos = {}
            for x in range(r, 1 << h, 1 << l):
                f, c = reglas(x >> l, l, u, p, h)
                for origen in (x, x+(1 << h)):
                    assert (f, c) == directo(origen, l, h)
                datos[x] = f, c
            punto = fila('intercambio_'+str(l), l, h, datos)
            ambas = len(punto['ambas'])
            f, c = len(punto['formula'])+ambas, len(punto['copa'])+ambas
            n = len(datos)
            assert f == n - (1 << max(0, h-11))
            assert c == n//2 - 1
            assert c-ambas == max(0, (1 << max(0, h-12))-1)
            print(l, h, n, f, c, ambas, c-ambas, n-f-c+ambas, Fraction(f+c,n))
            yield punto


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--valoracion', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.hasta < 8:
        parser.error('El primer tablero usa ocho cifras')
    if args.valoracion < 5:
        parser.error('Se requiere una valoración máxima de al menos cinco')
    lineas = [json.dumps(f, separators=(',', ':')) for f in control(args.hasta, args.valoracion)]
    if args.salida:
        args.salida.write_text('\n'.join(lineas)+'\n', encoding='utf-8')
