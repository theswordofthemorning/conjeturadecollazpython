"""Tritonas. Reconstrucción desde los tramos finales con dos impares de exceso."""
from argparse import ArgumentParser
from collections import Counter

from control_logaritmo import corte, inversa, paso, valor


def directa(n, l):
    p = 0
    for _ in range(l):
        p += n % 2
        n = paso(n)
    return n, p


def tabla(bits):
    return [(y, 3**p, p) for y, p in
            (directa(n, bits) for n in range(1 << bits))]


def saltos(n, l, datos, bits):
    p = 0
    mascara = (1 << bits)-1
    while l >= bits:
        y, factor, peso = datos[n & mascara]
        p += peso
        n = y + factor*(n >> bits)
        l -= bits
    final, extra = directa(n, l)
    return final, p+extra


def precalcula(k, datos, bits):
    # Llegar con la firma (1,k+1) a 2k se conserva al añadir dos pasos.
    # Basta recorrer el intervalo final una vez y hallar el primer k.
    cota = 4**k//3**(k+1)
    nuevas = [[] for _ in range(k+1)]
    for w in range(1, cota+1):
        if saltos(w, 2*k, datos, bits) != (1, k+1):
            continue
        u = w
        for i in range(k+1):
            if u == 1:
                nuevas[i].append(w)
                break
            u = paso(paso(u))
        else:
            raise AssertionError((k, w))
    return nuevas


def candidatos(k, w, cuenta):
    # W=w, d=2k-l, T^(i+1) v = 2^l + w/2^d con entrada i impar.
    d = 0
    while w % (1 << d) == 0:
        l = 2*k-d
        sitio = (1 << l)+(w >> d)
        if sitio % 3 == 2:
            cuenta['fronteras'] += 1
            capa = [(2*sitio-1)//3]
            for i in range(d+1):
                j = i+1+l
                siguiente = []
                for v in capa:
                    if v % 3 == 2:
                        # v es el lado que alcanza 1+3^(k+1).
                        yield j, v, 3*v+2
                        if v % 9 == 8:
                            yield j, (v-2)//3, (v-2)//3
                        siguiente.append((2*v-1)//3)
                    siguiente.append(2*v)
                capa = siguiente
        d += 1


def verificar(tope, contraste, bits):
    datos = tabla(bits)
    nuevas = precalcula(tope, datos, bits)
    colas = []
    print('k, H, cota de W, colas, fronteras, candidatos, mejoras')
    for k in range(1, tope+1):
        h = 2*k+1
        x = 1 << h
        b = 1+3**(k+1)
        assert corte(x, h) == (h, 1, b)
        colas.extend(nuevas[k])
        cota = 4**k//3**(k+1)
        if k <= 36:
            control = [w for w in range(1, cota+1) if directa(w, 2*k) == (1, k+1)]
            assert sorted(colas) == control
        if k < 22:
            assert not colas
        if k == 22:
            assert colas == [167]
        cuenta = Counter()
        enlaces = set()
        for w in colas:
            for j, z, u in candidatos(k, w, cuenta):
                if (j, z) >= (h, x):
                    continue
                cuenta['candidatos'] += 1
                if saltos(u, j, datos, bits)[0] != 1:
                    continue
                assert sorted((valor(z, j), valor(3*z+2, j))) == [1, b]
                enlaces.add((j, z))
        if h <= contraste:
            e = inversa(x, h, 1, b)
            assert (e is None) == (not enlaces)
        if k in (1, 10, 21, 22, 23, 24, 25, 30, 36, 40, 45, 50, 55, tope) or enlaces:
            print(k, h, cota, len(colas), cuenta['fronteras'], cuenta['candidatos'], len(enlaces))
        if enlaces:
            print('Testigo de menor fecha', min(enlaces))
    print('Contraste de colas hasta k', min(36, tope), 'e inversión hasta H', contraste)


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--k', type=int, required=True)
    opciones.add_argument('--contraste', type=int, required=True)
    opciones.add_argument('--bits', type=int, required=True)
    args = opciones.parse_args()
    if not 3 <= args.contraste <= 2*args.k+1 or args.bits < 1:
        opciones.error('Se requiere 3 ≤ contraste ≤ 2k+1 y un paso de bloque positivo')
    verificar(args.k, args.contraste, args.bits)
