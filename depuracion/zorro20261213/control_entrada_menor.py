"""Control inverso de todas las visitas hasta i+m y cotejo independiente de la unión."""
from argparse import ArgumentParser


def paso(a):
    impar = a & 1
    return (a+impar*(2*a+1)) >> 1


def camino(a, h):
    yield a
    for _ in range(h):
        a = paso(a)
        yield a


def visita(z, j):
    yield z
    if j:
        yield from visita(2*z, j-1)
        if z % 3 == 2:
            yield from visita((2*z-1)//3, j-1)


def primero(a, b, h):
    izq, der = list(camino(a, h)), list(camino(b, h))
    for i, n in enumerate(izq):
        if n in der:
            j = der.index(n)
            for t, z in enumerate(camino(n, h)):
                if z == 1:
                    return a, b, i, j, n, t
            raise ValueError(n)
    raise ValueError((a, b, h))


def inversas(limite, tope, muestras):
    print('m orígenes_con_fecha caminos_inversos mayor_reloj')
    for m in range(tope+1):
        q = 3**(m+1)
        total = cantidad = 0
        for i in range(limite+1):
            modulo = 2**i
            r = -3*pow(9*q, -1, modulo) % modulo
            for u in range(muestras):
                k = q*(r+modulo*u)
                x = 9*k+2
                assert (x+1) % modulo == 0
                destino = list(camino(x, i))[-1]
                bajo = destino
                for a in visita(destino, i+m):
                    total += 1
                    assert a >= 6*k+1
                    assert a % 9 != 2 or a >= x
                    assert a % 81 != 20 or a >= 9*x+2
                    bajo = min(a, bajo)
                if i == 0 and m >= 1:
                    assert bajo == 6*k+1 and paso(bajo) == x
                cantidad += 1
        print(m, cantidad, total, limite+m)
    # Borde sin la condición ternaria y ejemplo de llegada más tardía.
    assert 9*2+2 == 81*0+20
    assert 9*66+2 == list(camino(81*52+20, 6))[-1]
    print('k=2 y k=66, entradas desde la derecha a fechas 0 y 6')


def franja(h):
    a, b = 2**h, 2**(h+1)
    contados = [0]*10
    testigos = [None]*10
    alto = None
    for k in range(a, b):
        x = 9*k+2
        y = 81*k+20
        izq = set(camino(x, h))
        der = set(camino(y, h))
        if not izq.isdisjoint(der):
            grupo = 0
        elif max(min(izq), min(der)) <= x//12-1:
            grupo = 1
        elif min(der) <= x//12-1 and x % 1944 == 551:
            grupo = 2
        elif min(der) <= x//12-1 and x % 1944 == 767:
            grupo = 3
        elif min(der) <= x//12-1 and x % 243 == 137:
            grupo = 4
        elif min(der) <= x//12-1 and x % 243 in (38, 65) and min(camino(
                (8*x-7)//27 if x % 243 == 38 else (16*x-14)//27, h)) <= x//12-1:
            grupo = 5
        else:
            v, w = 4*x+1, 0
            while v % 3 == 0:
                w += 1
                v //= 3
            if (2**(w-1)*v) % 81 == 44 or (w >= 4 and (2**w*v) % 81 == 44):
                grupo = 6
                if alto is None and min(izq | der) >= x:
                    alto = k
            elif k % 128 == 68:
                grupo = 7
            elif k % 256 == 100:
                grupo = 8
            elif w >= 12:
                grupo = 9
            else:
                continue
        contados[grupo] += 1
        if testigos[grupo] is None:
            testigos[grupo] = k
    print('Franja', h, 'directa dos 551 767 quince otras_4_7 triángulo vuelta2 vuelta3 potencia')
    print('Ganancias', *contados)
    print('Primeros', *testigos)
    print('Cubiertos', sum(contados), 'pendientes', a-sum(contados))
    print('Primer triángulo con ambos sitios sobre x', alto)
    print('k x R(x) i j sitio pasos_hasta_uno')
    for k in [testigos[3], testigos[6], alto]:
        if k is not None:
            print(k, *primero(9*k+2, 81*k+20, 1000))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--altura', type=int, required=True)
    p.add_argument('--racha', type=int, required=True)
    p.add_argument('--exceso', type=int, required=True)
    p.add_argument('--muestras', type=int, required=True)
    args = p.parse_args()
    if not __debug__ or min(args.altura, args.racha, args.exceso) < 0 or args.muestras < 1:
        p.error('Se necesitan comprobaciones activas, plazos naturales y muestras positivas.')
    inversas(args.racha, args.exceso, args.muestras)
    franja(args.altura)
