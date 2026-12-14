"""Comparación exacta de ordinales, saldos, cobertura y tres niveles del atajo T."""
from argparse import ArgumentParser
from itertools import combinations, product

from control_cuenta_camaleonas import ciclos, palabra, realizar
from control_maximo_camaleonas import automata, leer


def historia(x, h):
    valores = [x]
    pesos = [0]
    marcas = []
    for _ in range(h):
        bit = x & 1
        x = ((1 + 2*bit)*x + bit) >> 1
        valores.append(x)
        pesos.append(pesos[-1] + bit)
        marcas.append(pesos[-1] if bit else 0)
    return valores, pesos, marcas


def errores(a, b):
    return [i for i, (p, q) in enumerate(zip(a, b, strict=True)) if p != q]


def longitud(indices, d):
    """Elimina las d−1 mayores separaciones interiores."""
    if not indices:
        return 0
    assert d >= 1
    huecos = sorted((b-a-1 for a, b in zip(indices, indices[1:])), reverse=True)
    return indices[-1] + 1 - indices[0] - sum(huecos[:d-1])


def verificar_coberturas(limite):
    casos = 0
    for h in range(limite + 1):
        for bits in product((0, 1), repeat=h):
            puntos = [i for i, b in enumerate(bits) if b]
            for d in range(1, len(puntos) + 1):
                mejor = h
                for cortes in combinations(range(1, len(puntos)), d-1):
                    extremos = (0,) + cortes + (len(puntos),)
                    suma = sum(puntos[b-1] + 1 - puntos[a] for a, b in zip(extremos, extremos[1:]))
                    mejor = min(mejor, suma)
                assert mejor == longitud(puntos, d)
                casos += 1
    print(f'Coberturas cotejadas con todos los cortes hasta h={limite} | {casos}')


def parejas(hasta, h):
    datos = [historia(x, h) for x in range(hasta + 1)]
    tres = [3**i for i in range(h+1)]
    casos = nulos = reunion_sola = invertidos = bloques = 0
    ejemplo = None
    for x, y in product(range(1, hasta + 1), repeat=2):
        a, p, u = datos[x]
        b, q, v = datos[y]
        saldo = [((tres[h-p[i]]*a[i] - tres[h-q[i]]*b[i]) << i) for i in range(h+1)]
        suma = tres[h]*(x-y)
        activos = 0
        impares_a, impares_b = [], []
        for i in range(h+1):
            casos += 1
            assert suma == saldo[i] and suma % (1 << i) == 0
            assert (suma == 0) == (a[i] == b[i] and p[i] == q[i])
            nulos += suma == 0
            reunion_sola += a[i] == b[i] and p[i] != q[i]
            mismos = sum(t == r for t, r in zip(impares_a, impares_b))
            movidos = max(p[i], q[i]) - mismos
            assert abs(p[i]-q[i]) <= movidos <= activos <= 2*movidos
            if i == h:
                break
            if a[i] & 1:
                impares_a.append(i)
            if b[i] & 1:
                impares_b.append(i)
            if u[i] != v[i]:
                activos += 1
                suma += ((a[i]&1)*tres[h-p[i+1]] - (b[i]&1)*tres[h-q[i+1]]) << i
        for t, fin in combinations(range(h+1), 2):
            ancho = fin-t
            r = (a[fin] << ancho) - tres[p[fin]-p[t]]*a[t]
            s = (b[fin] << ancho) - tres[q[fin]-q[t]]*b[t]
            assert 0 <= r <= tres[ancho] and 0 <= s <= tres[ancho]
            positivo = (r*tres[h-p[fin]]) << t
            negativo = (s*tres[h-q[fin]]) << t
            assert saldo[t] + positivo - negativo == saldo[fin]
            if saldo[fin] and saldo[t] + positivo == 0:
                assert saldo[t] - negativo != 0
                invertidos += 1
                if ejemplo is None:
                    ejemplo = (x, y, t, fin)
            bloques += 1
    print(f'Pares ordenados entre 1 y {hasta}, cortes de 0 a {h} | {casos}')
    print(f'Saldos nulos | {nulos} | Sólo coincide el valor | {reunion_sola}')
    print(f'Intervalos | {bloques} | Orden invertido | {invertidos} | Primer (x,y,t,fin) | {ejemplo}')


def ejemplos():
    a, p, u = historia(4, 20)
    b, q, v = historia(5, 20)
    assert (a[3], p[3]) == (b[3], q[3]) == (2, 1) and errores(u, v) == [0, 2]
    b, q, v = historia(1, 20)
    assert a[1:] == b[1:] and p[1] != q[1]
    assert errores(palabra(4, 20), palabra(1, 20)) == [0]
    print(f'4 y 1 en 20 entradas | Hamming 1 | Ordinales {len(errores(u, v))}')
    valores, pesos, _ = historia(27, 70)
    assert valores[-1] == 1 and pesos[-1] == 41
    a, p, u = historia(27, 35)
    b, q, v = historia(a[-1], 35)
    puntos = errores(u, v)
    print(f'27 en 70 entradas | pesos {p[-1]} y {q[-1]} | Hamming {len(errores(palabra(27,35), palabra(b[0],35)))} | Ordinales {len(puntos)}')


def construir(h, p, b, paso):
    a = [None]*h
    for i in range(b):
        a[i*paso:i*paso+2] = [1, 0]
    libres = iter([0]*(h-p-b) + [1]*(p-b))
    a = [next(libres) if bit is None else bit for bit in a]
    z = a.copy()
    for i in range(b):
        z[i*paso:i*paso+2] = [0, 1]
    return tuple(a + z)


def niveles(escalas):
    _, aristas = automata()
    assert all(palabra(f, 4) != (0, 0, 0, 0) for f in ciclos())
    print('u q k | h | errores | longitud con un intervalo | mínimo D | tramos | bits de x')
    for u, q in [(654, 412), (569, 378), (449, 330)]:
        assert 3**(6*q) <= 2**(7*u)
        numerador = 2**u * q**q * (u-q)**(u-q)
        assert numerador <= (1 << (9*u//50))*u**u and 30*(9*u//50)+1 <= 11*(u//2)
        for k in escalas:
            j = u*k
            h, p = j//2, q*k//2
            for b, paso in [(0, 2), (h//20, 2), (h//20, 20)]:
                bits = construir(h, p, b, paso) + (0,)*(j%2)
                x = realizar(bits)
                if x % 3 == 0:
                    x += 1 << j
                valores, pesos, _ = historia(x, j)
                assert x % 3 and pesos[-1] == q*k and palabra(x, j) == bits
                assert numerador**k <= x*(u**u)**k
                a, s, r = historia(x, h)
                z, t, v = historia(valores[h], h)
                assert (a[-1], s[-1]) != (z[-1], t[-1]) and s[-1] == t[-1] == p
                puntos = errores(r, v)
                assert len(puntos) == 2*b
                d = 0 if not puntos else (1 if paso == 2 else b)
                assert 10*longitud(puntos, d) <= h
                if d > 1:
                    assert 10*longitud(puntos, d-1) > h
                print(u, q, k, '|', h, '|', len(puntos), '|', longitud(puntos, 1),
                      '|', d, '|', leer(bits, aristas), '|', x.bit_length())


def bordes(escalas):
    casos = exactos = fuera = 0
    for u, q in [(654, 412), (569, 378), (449, 330)]:
        for k in escalas:
            j = u*k
            h, p = j//2, q*k//2
            for falta in (0, 1):
                ancho = h//5 + falta
                largo = h-ancho
                for t in (0, ancho//2, ancho):
                    v = ancho-t
                    pares = ([t-2] if t else []) + ([h-v] if v else [])
                    a = [None]*h
                    for i in pares:
                        a[i:i+2] = [1, 0]
                    libres = iter([1]*(p-len(pares)) + [0]*(h-p-len(pares)))
                    a = [next(libres) if bit is None else bit for bit in a]
                    b = a.copy()
                    for i in pares:
                        b[i:i+2] = [0, 1]
                    bits = tuple(a+b) + (0,)*(j%2)
                    x = realizar(bits)
                    valores, pesos, _ = historia(x, j)
                    assert x > 0 and pesos[-1] == q*k
                    _, _, marcas = historia(x, h)
                    _, _, otras = historia(valores[h], h)
                    indices = [-1] + errores(marcas, otras) + [h]
                    assert max(b-a-1 for a, b in zip(indices, indices[1:])) == largo
                    assert marcas[t:t+largo] == otras[t:t+largo]
                    assert (5*largo >= 4*h) == (falta == 0)
                    casos += 1
                    if falta:
                        fuera += 1
                        continue
                    exactos += 5*largo == 4*h
                    distancia = abs(valores[t] - valores[h+t])
                    assert distancia and distancia % (1 << largo) == 0
                    assert (1 << (5*h)) <= x**12
                    assert (2**u*q**q*(u-q)**(u-q))**k <= x*(u**u)**k
    print(f'Tramo común, k={escalas} | {casos} testigos | igualdad 5ℓ=4h en {exactos} | un paso por debajo en {fuera}')


def main():
    parser = ArgumentParser()
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--plazo', type=int, required=True)
    parser.add_argument('--coberturas', type=int, required=True)
    parser.add_argument('--escalas', type=int, nargs='+', required=True)
    parser.add_argument('--bordes', type=int, nargs='+', required=True)
    args = parser.parse_args()
    if min(args.hasta, args.plazo, args.coberturas, *args.escalas, *args.bordes) < 1:
        parser.error('Los parámetros deben ser positivos')
    if not __debug__:
        parser.error('Ejecutar sin -O para comprobar las identidades')
    verificar_coberturas(args.coberturas)
    parejas(args.hasta, args.plazo)
    ejemplos()
    niveles(args.escalas)
    bordes(args.bordes)


if __name__ == '__main__':
    main()
