"""Controles enteros de las visitas a 9t+7, la ley auxiliar y los dos relojes."""
from argparse import ArgumentParser
from fractions import Fraction


def trayectoria(x, pasos):
    sitios, pesos = [x], [0]
    for _ in range(pasos):
        pesos.append(pesos[-1] + x % 2)
        x = x // 2 if x % 2 == 0 else (3*x+1) // 2
        sitios.append(x)
    return sitios, pesos


def entradas(y, tope, impares):
    """Árbol inverso, con los pares libres. Desde x restan a lo sumo w impares."""
    pila = [(y, 0, impares)]
    while pila:
        x, j, w = pila.pop()
        if (x+1)*2**w > (tope+1)*3**w:
            continue
        if x <= tope:
            yield x, j, impares-w
        pila.append((2*x, j+1, w))
        if w and x % 3 == 2:
            pila.append(((2*x-1)//3, j+1, w-1))


def rachas(radio, cifras, longitud):
    consultas = testigos = 0
    for r in range(cifras+1):
        for escala in sorted({r, r+4}):
            for k in range(radio+1):
                t = k * 3**escala
                u, a = 9*t+7, 12*t+9
                for i, y in enumerate(trayectoria(u, longitud)[0]):
                    if (u+1) % 2**i:
                        break
                    tope = 81*t+64 if escala == r+4 else a
                    datos = []
                    for x, j, w in entradas(y, tope, i+r+2):
                        camino, pesos = trayectoria(x, j)
                        assert camino[-1] == y and pesos[-1] == w
                        assert (x, j) == (u, i) or x >= a
                        if escala == r+4:
                            assert x % 81 != 64
                        datos.append((x, j, w))
                    assert (u, i, i) in datos and (a, i+2, i+1) in datos
                    testigos += len(datos)
                    consultas += 1
    print(f'Rachas, k=0..{radio}, r=0..{cifras}, t=k·3^r o k·3^(r+4), i≤{longitud}')
    print(f'{consultas} consultas con repeticiones, {testigos} caminos inversos cotejados')
    assert trayectoria(64, 2)[0][-1] == 16 == 9*1+7
    sitios, pesos = trayectoria(191, 11)
    assert sitios[-1] == 205 == 9*22+7 and pesos[-1] == 7
    print('Sin cifras extras, T²(64)=16. Con siete impares, T¹¹(191)=205.')


def palabras(s, libres):
    h = s+libres
    # Tres representantes por palabra, con las mismas cifras ternarias bajas.
    modulo = 3**4
    primero = (-8*pow(9*modulo, -1, 2**s)) % 2**s
    vistas = set()
    masa = retenidas = excluidos = 0
    for k in range(2**libres):
        t = modulo*(primero+2**s*k)
        u = 9*t+7
        x, a = trayectoria(u, h)
        y, b = trayectoria(9*u+1, h)
        assert a[s] == s and b[s] == s-3 and x[s] == 3*y[s]+2
        vistas.add(tuple(z % 2 for z in x[s:h]))
        if any(a[i] <= 2+b[i] for i in range(s, h+1)):
            continue
        impares = a[h]-s
        masa += 631**impares * 369**(libres-impares)
        retenidas += 1
        ocurrencias = set()
        for l in range(3):
            otro = u + l*9*modulo*2**h
            izq, ax = trayectoria(otro, h)
            der, by = trayectoria(9*otro+1, h)
            assert (a, b) == (ax, by)
            for i, z in enumerate(izq):
                assert z == x[i]+l*9*modulo*2**(h-i)*3**a[i]
                for j, v in enumerate(der):
                    if z == v:
                        assert (i, j) not in ocurrencias
                        ocurrencias.add((i, j))
            excluidos += int(bool(set(izq).intersection(der)))
    assert len(vistas) == 2**libres
    assert masa*631 >= 262*1000**libres
    print(f'{s} impares iniciales, {libres} bits libres, {retenidas}/{len(vistas)} palabras retenidas')
    print(f'Masa {Fraction(masa, 1000**libres)} ≥ 262/631')
    print(f'{excluidos} reuniones físicas en {3*retenidas} representantes retenidos, i,j≤{h}')


def margenes():
    assert 3**631 > 2**1000 and 3**200 < 2**317
    assert 1000**10000 > 2**9498 * 631**6310 * 369**3690
    holgura = 1-Fraction(122, 125)-Fraction(3, 200)*Fraction(317, 200)
    total = holgura+Fraction(120, 125)*Fraction(9498, 10000)
    assert holgura > 0 and total > Fraction(912, 1000) and 23**25 < 2**114
    print(f'Holgura > {holgura}, exponente > {total} > 114/125, 23^25 < 2^114')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--radio', type=int, required=True)
    parser.add_argument('--cifras', type=int, required=True)
    parser.add_argument('--longitud', type=int, required=True)
    parser.add_argument('--racha', type=int, required=True)
    parser.add_argument('--libres', type=int, required=True)
    args = parser.parse_args()
    if min(vars(args).values()) < 0 or args.racha < 3:
        parser.error('Se requieren parámetros naturales y racha ≥ 3.')
    margenes()
    rachas(args.radio, args.cifras, args.longitud)
    palabras(args.racha, args.libres)
