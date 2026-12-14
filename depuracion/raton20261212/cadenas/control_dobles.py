"""Las discrepancias se localizan en dos órbitas calculadas por separado."""
from argparse import ArgumentParser
from collections import Counter
from math import gcd


def orbita(x, pasos):
    valores = [x]
    pesos = [0]
    for _ in range(pasos):
        pesos.append(pesos[-1]+(x & 1))
        x = (3*x+1)//2 if x & 1 else x//2
        valores.append(x)
    return valores, pesos


def extra(n):
    return (293*n+499)//500


def revisar(fila, otra, inicio, i, j, fin):
    # i y j son los dos desacuerdos. Se orienta el primero hacia el impar.
    if not fila[0][i] & 1:
        fila, otra = otra, fila
    x, pesos = fila
    y, otros = otra
    a, b, c = i-inicio, j-i-1, fin-j-1
    p = pesos[i]-pesos[inicio]
    q = pesos[j]-pesos[i+1]
    assert p == otros[i]-otros[inicio] and q == otros[j]-otros[i+1]
    u, r = divmod(x[inicio]-y[inicio], 1 << a)
    v, s = divmod(x[i+1]-y[i+1], 1 << b)
    assert not r and not s and u % 2 and v % 2
    assert x[i]-y[i] == 3**p*u and x[j]-y[j] == 3**q*v
    z = (x[j] << b)-3**q*x[i+1]
    assert z == (y[j] << b)-3**q*y[i+1] and 0 <= z <= 3**b-2**b
    w = 4*z+2**(b+1)-3**q
    assert w % 2 and abs(w) <= 7*3**b
    parcial = w-3**(p+q+1)*u
    igual = x[j] % 2
    total = parcial+igual*8*3**q*(v << b)
    dif = x[j+1]-y[j+1]
    assert total == (2*igual-1)*(dif << (b+2))
    if not dif:
        return 'reunión', None
    assert dif % (1 << c) == 0
    if not parcial:
        assert igual and dif % 4 == 2 and c <= 1
    if c >= 2:
        assert parcial and parcial % (1 << b) == 0
    bits = max(x[inicio], y[inicio]).bit_length()
    siguiente = bits+extra(a+1)
    assert a < bits and b < siguiente
    precio = abs(w*u)*max(1, abs(igual*8*v))
    ancho = b+extra(b)+3+bits-a+3+siguiente-b
    assert precio <= 2**ancho and ancho <= 10*(bits+1)
    # El exceso medido omite la constante desconocida del teorema diofántico.
    exceso = 500*(a+b+c)-1001*bits-293*(a+b)
    tipo = 'anulación' if not parcial else 'igual' if igual else 'opuesta'
    return tipo, exceso


def pares(bits, pasos):
    filas = [orbita(x, pasos) for x in range(1, 2**bits+1)]
    cuenta = Counter()
    maximo = None
    prefijos = 0
    for k, fila in enumerate(filas):
        x = fila[0]
        for otra in filas[k+1:]:
            y = otra[0]
            tope = next((i for i in range(1, pasos+1) if x[i] == y[i]), pasos+1)
            prefijos += tope
            cortes = [-1]+[i for i in range(min(tope, pasos)) if (x[i]-y[i]) % 2]+[min(tope, pasos)]
            for antes, i, j, fin in zip(cortes, cortes[1:], cortes[2:], cortes[3:]):
                tipo, exceso = revisar(fila, otra, antes+1, i, j, fin)
                cuenta[tipo] += 1
                if exceso is not None and (maximo is None or exceso > maximo[0]):
                    maximo = exceso, x[0], y[0], antes+1, i, j, fin
    print(f'Pares 1≤x<y≤{len(filas)} | pasos {pasos} | prefijos distintos incluido el vacío {prefijos}')
    print(f'Tres tramos {sum(cuenta.values())} | {sorted(cuenta.items())}')
    print(f'Máximo de 500(a+b+c)−1001B−293(a+b) | exceso, x, y, inicio, i, j, fin {maximo}')


def construir(palabra):
    peso = resto = 0
    for i, bit in enumerate(palabra):
        if bit:
            resto = 3*resto+2**i
            peso += 1
    modulo = 1 << len(palabra)
    x = (-resto*pow(3**peso, -1, modulo)) % modulo or modulo
    fila = orbita(x, len(palabra))
    assert [v % 2 for v in fila[0][:-1]] == palabra
    return fila


def construidos(tramo):
    cuenta = Counter()
    for b in range(tramo+1):
        for palabra in range(2**b):
            centro = [(palabra >> i) & 1 for i in range(b)]
            for lado in (0, 1):
                for c in (0, 1, 2, 6):
                    antes = [1, 0, 1] if c % 2 else []
                    despues = [i % 2 for i in range(c)]
                    x = construir(antes+[1]+centro+[lado]+despues+[1])
                    y = construir(antes+[0]+centro+[1-lado]+despues+[0])
                    a = len(antes)
                    tipo, _ = revisar(x, y, 0, a, a+b+1, a+b+2+c)
                    assert tipo != 'reunión'
                    cuenta[c] += 1
    print(f'Todas las palabras centrales hasta {tramo} bits | ambas orientaciones | por longitud final {sorted(cuenta.items())}')


def ordenes(orden):
    total = 0
    for n in range(2, orden+1):
        for h in range(1, n):
            r = n//gcd(n, h)
            for t in (r, 2*r):
                for u in range(1, r):
                    v = u*h % n
                    assert n//t <= min(v, n-v)
                    total += 1
    assert 3**41 <= 2**65
    assert 795*125+293*49*5 <= 500*343
    assert 6*8 <= 49
    print(f'Órdenes con períodos de 2 a {orden} | separaciones verificadas {total}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for nombre in ['bits', 'pasos', 'tramo', 'orden']:
        parser.add_argument('--'+nombre, type=int, required=True)
    args = parser.parse_args()
    if args.bits < 1 or args.pasos < 2 or args.tramo < 0 or args.orden < 2:
        parser.error('Mínimos de un bit, dos pasos, tramo cero y orden dos.')
    pares(args.bits, args.pasos)
    construidos(args.tramo)
    ordenes(args.orden)
