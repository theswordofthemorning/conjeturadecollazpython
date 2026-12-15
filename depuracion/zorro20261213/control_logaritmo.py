"""Enlaces con fecha individual. Los conteos se hacen en positivos físicos."""
from argparse import ArgumentParser
from collections import Counter


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def corte(x, limite):
    a, b = x, 3*x+2
    h = 0
    while h < limite and min(a, b) > 1:
        h += 1
        a, b = paso(a), paso(b)
    return h, a, b


def valor(n, pasos):
    for _ in range(pasos):
        n = paso(n)
    return n


def inversa(x, h, a, b):
    # El antecesor w de a puede desempeñar cualquiera de los dos papeles.
    capa = [a]
    for j in range(h+1):
        siguiente = []
        for w in capa:
            if w % 3 == 2:
                if (j < h or w < x) and valor(3*w+2, j) == b:
                    return j, w
                z = (w-2)//3
                if z % 3 == 2 and (j < h or z < x) and valor(z, j) == b:
                    return j, z
                siguiente.append((2*w-1)//3)
            siguiente.append(2*w)
        capa = siguiente
    return None


def directas(x, h, a, b):
    # Independiente de la generación inversa. 3z+2 ≤ 2^j max(a,b).
    for j in range(h+1):
        tope = ((max(a, b) << j)-2)//3
        if j == h:
            tope = min(tope, x-1)
        for z in range(2, tope+1, 3):
            u, v = z, 3*z+2
            for _ in range(j):
                u, v = (u+(2*u+1)*(u & 1)) >> 1, (v+(2*v+1)*(v & 1)) >> 1
            if (u, v) in ((a, b), (b, a)):
                return j
    return None


def testigo(x, limite, contraste):
    h, a, b = corte(x, limite)
    assert h >= x.bit_length()-1
    assert h == limite or min(a, b) == 1
    enlace = inversa(x, h, a, b)
    if enlace is not None:
        j, z = enlace
        assert z > 0 and z % 3 == 2 and (j, z) < (h, x)
        assert (valor(z, j), valor(3*z+2, j)) in ((a, b), (b, a))
    if limite <= contraste:
        assert directas(x, h, a, b) == (None if enlace is None else enlace[0])
    return enlace


def contar(hasta, extra, contraste):
    print('H, población de S, adelantos, empates sin adelanto, quedan, quedan con', extra, 'más')
    for h in range(3, hasta+1):
        c = Counter()
        inicio = (1 << h)+(8-(1 << h)) % 12
        for x in range(inicio, 2 << h, 12):
            e = testigo(x, h, contraste)
            if e is not None:
                c['adelanto' if e[0] < h else 'empate'] += 1
                if h <= contraste:
                    assert testigo(x, h+extra, contraste) is not None
            else:
                c['quedan'] += 1
                if testigo(x, h+extra, contraste) is None:
                    c['final'] += 1
        n = ((2 << h)+3)//12-((1 << h)+3)//12
        assert c['adelanto']+c['empate']+c['quedan'] == n
        print(h, n, c['adelanto'], c['empate'], c['quedan'], c['final'])
        if h == 17:
            assert (c['adelanto'], c['empate'], c['quedan']) == (6599, 71, 4253)
    for t in (0, 1, 2, 10, 2**32, 3**20):
        x, z = 416+6912*t, 44+768*t
        assert corte(x, 8) == corte(z, 8) == (8, 5+81*t, 44+729*t)
    print('Empate con pesos distintos comprobado en seis parámetros')


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--hasta', type=int, required=True)
    opciones.add_argument('--extra', type=int, required=True)
    opciones.add_argument('--contraste', type=int, required=True)
    args = opciones.parse_args()
    if not 3 <= args.contraste <= args.hasta or args.extra < 0:
        opciones.error('Se requiere 3 ≤ contraste ≤ hasta y extra no negativo')
    contar(args.hasta, args.extra, args.contraste)
