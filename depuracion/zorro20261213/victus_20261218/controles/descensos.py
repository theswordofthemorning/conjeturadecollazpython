"""Censo exacto por pendiente. Python 3.10+ sin dependencias. Ejecutar sin -O."""
import argparse
from collections import Counter
from decimal import Decimal, localcontext
from pathlib import Path

RUTA = Path(__file__).resolve().parents[2]
PASO = 589824
CORTES = (30, 64, 128, 192, 256, 386, 565, 640, 1024, 2048, 4096, 8192)


def atajo(x, j):
    w = 0
    for _ in range(j):
        w += x & 1
        x = (3*x+1)//2 if x & 1 else x//2
    return x, w


def padres():
    filas = [tuple(map(int, s.split())) for s in
             (RUTA / 'padres_tres_20261215.txt').read_text().splitlines()]
    p = [a for a, *_ in filas]
    assert p == sorted(set(p)) and len(p) == 6800 and p[2452] == 212383
    assert all(1 < n < PASO and n % 2 for n in p)
    for j in range(1, 17):
        assert all(3**atajo(n, j)[1] > 1 << j for n in p)
    return p


def limites(h):
    # minimo[j] es el menor peso con 3^peso > 2^j. Se usa sólo para j positivo.
    minimo, w, potencia, umbral, peor = [0], 0, 1, 1, 0
    for j in range(1, h+1):
        dos = 1 << j
        while potencia < dos:
            potencia *= 3
            w += 1
        minimo.append(w)
        cota = (w-1)*dos // (3*(dos-potencia//3))+1
        if cota > umbral:
            umbral, peor = cota, j
    return minimo, umbral, peor


def pequenos(lista, umbral, horizonte):
    total = fecha = 0
    for r in lista:
        for n in range(r, umbral, PASO):
            x, p = n, 1
            for j in range(1, horizonte+1):
                if x & 1:
                    p *= 3
                    x = (3*x+1)//2
                else:
                    x //= 2
                if p < (1 << j) or x < n:
                    assert p < (1 << j) and x < n, (n, j)
                    break
            else:
                raise AssertionError(('ampliar el horizonte de control', n))
            fecha = max(fecha, j)
            total += 1
    return total, fecha


def supervivientes(h, minimo):
    # Dinámica hacia atrás. f[w] antes de la transición cuenta desde j+1.
    f = [int(w >= minimo[h]) for w in range(h+1)]
    for j in range(h-1, 15, -1):
        a = minimo[j]
        f = [0]*a + [f[w]+f[w+1] for w in range(a, j+1)]
    return f[11:17]


def contraste_corto(h, p, f):
    # Barrido físico de t, independiente de la dinámica de continuación.
    for w in range(11, 17):
        a = next(n for n in p if atajo(n, 16)[1] == w)
        total = 0
        for t in range(1 << (h-16)):
            n = a+PASO*t
            x = n
            for _ in range(h):
                x = (3*x+1)//2 if x & 1 else x//2
                if x < n:
                    break
            else:
                total += 1
        assert total == f[w-11], (h, w, total, f[w-11])


def calcular(cortes):
    p = padres()
    pesos = Counter(atajo(r, 16)[1] for r in p)
    assert sorted(pesos) == list(range(11, 17))
    minimo, umbral, peor = limites(max(cortes))
    total, fecha = pequenos(p, umbral, max(8192, max(cortes)))
    print('Padres por peso 11..16', *[pesos[w] for w in range(11, 17)])
    print('Umbral suficiente, índice decisivo, casos pequeños y última primera caída',
          umbral, peor, total, fecha)
    print('H,fracción pendiente 212383,peor padre,media sobre los 6800')
    salida = ['H,w16,padres,pendientes_en_cada_padre,exponente_del_denominador_2']
    with localcontext() as c:
        c.prec = 10
        for h in cortes:
            valores = supervivientes(h, minimo)
            if h == 30:
                contraste_corto(h, p, valores)
            den = 1 << (h-16)
            assert valores == sorted(valores) and 0 < valores[0] < valores[-1] <= den
            media = sum(k*pesos[w] for w, k in enumerate(valores, 11))
            print(h, *(f'{Decimal(a)/b:.8E}' for a, b in
                       ((valores[0], den), (valores[-1], den), (media, den*len(p)))),
                  sep=',', flush=True)
            for w, k in enumerate(valores, 11):
                salida.append(f'{h},{w},{pesos[w]},{k},{h-16}')
            if h == 640:
                assert valores[-1] * 100000 < 99 * den
            if h == 8192:
                assert valores[-1] * 10**100 < den
    return '\n'.join(salida)+'\n'


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Se necesitan los assert. Ejecute sin -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rapido', action='store_true')
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    filas = calcular(CORTES[:8] if args.rapido else CORTES)
    args.salida.write_text(filas, encoding='utf-8')
