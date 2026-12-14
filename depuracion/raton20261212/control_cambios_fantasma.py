"""Control de la suma por tramos. El tiempo cuenta aplicaciones del atajo T."""
from argparse import ArgumentParser
from itertools import combinations, product


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def fases():
    gs = []
    for origen in (-1, -5, -17):
        x = origen
        while -x not in gs:
            gs.append(-x)
            x = paso(x)
        assert x == origen
    assert len(gs) == 15
    return gs


def trayectoria(n, plazo):
    xs = [n]
    while xs[-1] != 1:
        if len(xs) > plazo:
            raise ArithmeticError((n, plazo))
        xs.append(paso(xs[-1]))
    return xs


def calcular(xs, guion):
    """Cada par del guion indica longitud y magnitud inicial de referencia."""
    q = sum(x % 2 for x in xs[:-1])
    precio = 1
    sumandos = []
    h = -xs[0]
    t = 0
    for l, g in guion:
        a = g-h
        sumandos.append((1 << t)*3**q*a)
        precio *= max(1, abs(a))
        assert (xs[t]+g) % (1 << l) == 0
        for _ in range(l):
            assert xs[t] % 2 == g % 2
            q -= g % 2
            g = -paso(-g)
            t += 1
        h = g
        assert sum(sumandos) == (1 << t)*3**q*(xs[t]+h) > 0
    assert t == len(xs)-1 and q == 0
    return sumandos, precio


def largos(xs, gs):
    """Todos los finales posibles de una primera imitación a partir de cada posición."""
    j = len(xs)-1
    tabla = []
    for t in range(j):
        fila = []
        for g in gs:
            v = xs[t]+g
            l = min(j-t, (v & -v).bit_length()-1)
            if l:
                fila.append((l, g))
        tabla.append(fila)
    return tabla


def cubrir(xs, gs):
    tabla = largos(xs, gs)
    j = len(xs)-1
    minimos = [0]*(j+1)
    for t in reversed(range(j)):
        minimos[t] = 1+min(minimos[t+b] for l, _ in tabla[t] for b in range(1, l+1))
    guion = []
    t = 0
    while t < j:
        l, g = max(tabla[t])
        guion.append((l, g))
        t += l
    assert len(guion) == minimos[0]
    return guion


def comprobar_borrados(hasta, largo, gs):
    numero, raiz = 0, 0
    for n in range(1, hasta+1):
        xs = [n]
        for _ in range(largo):
            xs.append(paso(xs[-1]))
        opciones = [[(1, g) for g in gs if x % 2 == g % 2] for x in xs[:-1]]
        for guion in product(*opciones):
            valores, _ = calcular(xs, guion)
            numero += 1
            total = sum(valores)
            elegido = next(c for k in range(1, largo+1)
                           for c in combinations(range(largo), k)
                           if sum(valores[i] for i in c) == total)
            raiz += elegido[0] > 0
            assert all(sum(valores[i] for i in parte) != 0 for k in range(1, len(elegido)+1)
                       for parte in combinations(elegido, k))
    print(f'Guiones unitarios de longitud {largo}, orígenes 1…{hasta}, total {numero}, '
          f'elecciones que omiten el primer término {raiz}')


def comprobar_suma(hasta):
    casos = 0
    for j in range(1, hasta+1):
        for n in range(1, 1 << j):
            pares = []
            x = n
            for i in range(j):
                if x % 2 == 0:
                    pares.append(i)
                x = paso(x)
            q = j-len(pares)
            z = 3**q*(n+1)
            lista = [(1 << k)*3**(q-k+i) for i, k in enumerate(pares)]
            assert z+sum(lista) == (1 << j)*(x+1)
            assert max([z]+lista) <= 6**j
            casos += 1
    print(f'Suma de pares con 1≤j≤{hasta} y 0<n<2^j, casos {casos}')


def main():
    p = ArgumentParser(description=__doc__)
    for parametro in ('hasta', 'plazo', 'cotejo', 'largo', 'suma'):
        p.add_argument('--'+parametro, type=int, required=True)
    args = p.parse_args()
    assert min(vars(args).values()) > 0
    comprobar_suma(args.suma)
    gs = fases()
    ejemplo, _ = calcular([2, 1, 2, 1], [(1, 10), (1, 61), (1, 82)])
    assert ejemplo == [36, 336, -36]
    print('Cancelación en 2', ejemplo)
    comprobar_borrados(args.cotejo, args.largo, gs)
    mayor = (0, 0, 0)
    for n in range(1, args.hasta+1):
        xs = trayectoria(n, args.plazo)
        guion = cubrir(xs, gs)
        _, precio = calcular(xs, guion)
        assert precio <= (n+136)*135**max(len(guion)-1, 0)
        mayor = max(mayor, (len(guion), len(xs)-1, n))
        if n == 27:
            print(f'27 a 1, pasos {len(xs)-1}, tramos mínimos {len(guion)}, producto {precio}')
            print('Tramos (longitud, magnitud)', guion)
    print(f'Hasta {args.hasta}, plazo {args.plazo}, máximo (tramos, pasos, origen)={mayor}')


if __name__ == '__main__':
    main()
