"""Cruce de sitios a plazo fijo. Enumerar l por sus paridades, sin muestreo."""
from argparse import ArgumentParser
from array import array

from control_triangulo import parametros
from saltos_simultaneos import leer


def separar(n):
    r = 0
    while n % 3 == 0:
        n //= 3
        r += 1
    return r, n


def plantillas(k):
    r, t = separar(k)
    e, v = separar(1+2**(2+2*r)*t)
    a = e-3
    ocho = (a >= 0 and 2**(a+2*r) <= 3**(a+r) and 2**(a+4)*v % 27 == 7)
    b = r-3
    f, u = separar(1+2**(1+2*r)*t)
    ochenta = b >= 2 and f == 2*b-1 and 2**(2*b+5)*u % 243 == 65
    return ocho, ochenta


def anterior(k, h, izq, der, bajo, otro):
    if not set(izq).isdisjoint(der) or (bajo and otro):
        return True
    if parametros(k) or k % 128 == 68 or k % 256 == 100 or (4*k+1) % 3**10 == 0:
        return True
    v, r = divmod(k, 27)
    if not otro:
        return False
    if k % 216 in (61, 85) or r == 15:
        return True
    if r in (4, 7):
        l = 8*v+1 if r == 4 else 16*v+4
        return 12*(min(leer(9*l+2, h)[0])+1) <= 9*k+2
    return False


def entradas(h, tope, emitir):
    # Al levantar l en 2^j, el destino cambia en la pendiente por 3^peso.
    def rama(l, a, p, j, origen):
        for lado, (m, r) in enumerate(((9, 2), (81, 20))):
            if a % m != r:
                continue
            if p % m:
                # Del extremo izquierdo al segundo sitio con menos de dos impares.
                assert origen == 0 and lado == 1 and p <= 27
                continue
            k, salto = (a-r)//m, p//m
            if k <= l and salto <= 2**j:
                continue
            u = max(0, (2**h-k+salto-1)//salto)
            for b in range(k+salto*u, 2**(h+1), salto):
                indice = l+2**j*u
                if indice < b:
                    emitir(b, indice, j, origen, lado)
                u += 1
        if j < tope:
            for e in (0, 1):
                n = a+e*p
                impar = n % 2
                rama(l+e*2**j, (3*n+1)//2 if impar else n//2,
                     p*3 if impar else p, j+1, origen)

    for origen, (p, a) in enumerate(((9, 2), (81, 20))):
        rama(0, a, p, 0, origen)


def contar(h, tope):
    n = 2**h
    previos, nuevos, solo_ocho, solo_ochenta = 0, 0, 0, 0
    # Base en los bits 0 y 1. Los bits 2 y 3 indican las dos plantillas.
    marcas = bytearray(n)
    activos = bytearray(n)
    minimos = [array('Q', [0])*(2*n) for _ in range(2)]
    testigos = {}
    for k in range(2*n):
        x = 9*k+2
        izq = leer(x, h)[0]
        der = leer(9*x+2, h)[0]
        m, q = min(izq), min(der)
        minimos[0][k], minimos[1][k] = m, q
        if k < n:
            continue
        bajo, otro = 12*(m+1) <= x, 12*(q+1) <= x
        if anterior(k, h, izq, der, bajo, otro):
            previos += 1
            continue
        o, c = plantillas(k)
        if otro and (o or c):
            solo_ocho += o
            solo_ochenta += c
            nuevos += 1
            testigos.setdefault('plantilla', k)
        marcas[k-n] = bajo+2*otro+4*o+8*c
        activos[k-n] = 1

    # Bits altos de marcas en orden p a x, R(p) a x, p a y, R(p) a y.
    def anotar(k, l, j, origen, lado):
        i = k-n
        if not activos[i] or 12*(minimos[1-origen][l]+1) > 9*k+2:
            return
        bit = 4+2*lado+origen
        if marcas[i] & (1 << bit):
            return
        marcas[i] |= 1 << bit
        if bit not in testigos:
            a = 9*l+2 if origen == 0 else 81*l+20
            destino = 9*k+2 if lado == 0 else 81*k+20
            assert leer(a, j)[0][-1] == destino
            testigos[bit] = (k, l, j)

    entradas(h, tope, anotar)
    extras = [0]*3
    con_origen = [0]*4
    for i, b in enumerate(marcas):
        if not activos[i]:
            continue
        if b & 2 and b & 12:
            continue
        if (b & (1+4+8+16+32)) and (b & (2+64+128)):
            grupo = 0 if b & 2 else 1 if b & 13 else 2
            extras[grupo] += 1
            for j in range(4):
                con_origen[j] += (b >> (4+j)) & 1
            testigos.setdefault('ambos'+str(grupo), i+n)
    print('h', h, 'tope', tope, 'total', n, 'anteriores', previos)
    print('ocho', solo_ocho, 'ochenta', solo_ochenta, 'unión nueva', nuevos)
    print('entradas adicionales hacia x, hacia y, hacia ambos', *extras)
    print('presencia en adicionales, con solapes, p-x R(p)-x p-y R(p)-y', *con_origen)
    print('cubiertos', previos+nuevos+sum(extras), 'pendientes', n-previos-nuevos-sum(extras))
    print('testigos de mecanismos', testigos)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    p.add_argument('--tope', type=int, required=True)
    a = p.parse_args()
    if not __debug__ or min(a.alturas) < 1 or a.tope < 0:
        p.error('Usar comprobaciones activas, alturas positivas y tope no negativo.')
    for h in a.alturas:
        contar(h, min(a.tope, h))
