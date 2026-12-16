"""Contrastar el potencial por niveles y la única ley sesgada por palabra."""
from argparse import ArgumentParser
from fractions import Fraction
from saltos_simultaneos import leer


def doses(i):
    return (i & -i).bit_length()-1


def potencial(tope):
    suma = reserva = g = 0
    for j in range(1, tope+1):
        e = doses(3**j-1)
        assert e == (1 if j % 2 else 2+doses(j))
        r = doses(j-1) if j > 1 else 5
        b = 3 + (min(r, 5) if j % 2 else 0)
        coste = 3*(3+e)-b
        antes = g
        g = Fraction(coste+g, 2)
        suma += g
        reserva += coste
        assert 2*g-antes == coste
        assert 32*suma <= 32*reserva <= 401*j+64
    print('Niveles, 3ΣF, parte entera de V', tope, reserva, int(suma))


def par(x, d, h):
    y = ((4*x+1)*9**d-1)//4
    i, a = 2*d, (9**d-1)//4
    for _ in range(h):
        if i == 0:
            return 0
        if a % 2:
            if x % 2:
                a = (a-3**(i-1))//2
                i -= 1
            else:
                a = (3*a+1)//2
                i += 1
        elif x % 2:
            a = (3*a+1-3**i)//2
        else:
            a //= 2
        x = (3*x+1)//2 if x % 2 else x//2
        y = (3*y+1)//2 if y % 2 else y//2
        assert y == 3**i*x+a
    return i


def contraste(h, r):
    H = h+79*h//1000
    tope, total, aciertos, pesos, separados = 0, 0, 0, 0, 0
    while 9**(tope+1) <= 4**H:
        tope += 1
    palabras = set()
    for k in range(2**h, 2**(h+1)):
        x = 9*k+r
        sitios, w = leer(x, H)
        palabra = sum((z % 2) << j for j, z in enumerate(sitios[:h]))
        palabras.add(palabra)
        masa = 2**(h-w[h])
        total += masa
        y = x
        sirven = alto = libre = True
        for d in range(1, tope+1):
            y = 9*y+2
            camino, v = leer(y, H)
            niveles = [2*d+b-a for a, b in zip(w[:h+1], v[:h+1])]
            saldo = par(x, d, h)
            assert saldo == (niveles[-1] if min(niveles) > 0 else 0)
            if saldo > H-h:
                assert all(2*d+b > a for a, b in zip(w, v))
            else:
                sirven = False
            alto &= 4*min(w[h], v[h]) >= h
            libre &= set(camino).isdisjoint(sitios)
        if sirven:
            aciertos += masa
            pesos += int(alto)*masa
            separados += int(libre)*masa
    assert total == 3**h and len(palabras) == 2**h
    print(h, H, r, tope, total, aciertos, pesos, separados)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--niveles', type=int, required=True)
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    args = p.parse_args()
    potencial(args.niveles)
    print('h H resto último masa margen margen_y_pesos margen_sin_reunión')
    for h in args.alturas:
        for r in (2, 8):
            contraste(h, r)
