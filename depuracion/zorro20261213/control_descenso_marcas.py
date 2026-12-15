"""Selección al combinar descenso desde n y la imagen de las treinta filas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import ceil, floor

from control_marcas import paso
from control_treinta import clases, minimo


def imagen(filas):
    unidades = set()
    for l, r, v, b, m, destino, _ in filas:
        if m == 3:
            assert destino == 0 and 729 % b == 0
            i = next(i for i in range(3) if (r+(i << l)) % 3 == 2)
            u = 2*(v+1+b*i)//3
            assert 3*u == 2*(v+1+b*i)
            unidades.update(range(u % b, 729, b))
    restos = sorted({u % 81 for u in unidades})
    assert len(restos) == 14 and len(unidades) == 9*len(restos)
    # Verificación inversa en las filas que bastan desde k=2.
    for k in range(2, 11):
        for a in range(1, 162, 2):
            if a % 3 == 0:
                continue
            u = 2**k*a
            y = 9*2**(k-2)*a-1
            test = any(y >= v and (y-v) % b == 0 and
                       (r+((y-v)//b << l)) % 3 == 2
                       for l, r, v, b, _, _, _ in filas if r in (56, 1052, 740))
            assert test == (u % 3 == 1 or u % 81 in (20, 56))
    print("Unidades a k=1", *restos)
    return Fraction(2*len(restos)+29, 3*54)


def comienzo(filas):
    # Los 12 bits de x fijan los del derecho. Para cada palabra se
    # conserva el peso y el primer k a partir del cual no hay descenso.
    inicios = Counter()
    for r in range(0, 4096, 4):
        if any(r % (1 << l) == t for l, t, *_ in filas):
            continue
        x = 3*r+2
        p = 0
        k = 1
        for i in range(1, 13):
            p += x % 2
            x = paso(x)
            while 3**(p+k+1) < 1 << (i+k+1):
                k += 1
        inicios[p, k] += 1
    assert sum(inicios.values()) == 845
    return inicios


def sobrevivientes(inicios, hasta):
    # El estado (p,k) guarda el peso y la valoración mínima que permite
    # todas las comparaciones. Si deja de bastar k, se aumenta hasta el
    # primer exponente admisible. No se trunca la distribución ternaria.
    estados = inicios
    for i in range(12, hasta+1):
        if i > 12:
            nuevos = Counter()
            for (p, k), cuenta in estados.items():
                r = k
                while 3**(p+r+1) < 1 << (i+r+1):
                    r += 1
                nuevos[p, r] += cuenta
                nuevos[p+1, k] += cuenta
            estados = nuevos
        assert sum(estados.values()) == 845 << (i-12)
        yield i, estados


def exceso(estados, i):
    total = Counter()
    for (_, k), cuenta in estados.items():
        total[k] += cuenta
    return sum(n*(Fraction(35, 54) if k == 1 else Fraction(25, 54*3**(k-1)))
               for k, n in total.items()) / (1 << (i-2))


def contraste(filas, plazo):
    # Enumerar todos los restos exteriores y leer las pendientes mediante
    # diferencias físicas de dos enteros en la misma clase binaria.
    hist = Counter()
    for r in range(0, 1 << plazo, 4):
        if any(r % (1 << l) == t for l, t, *_ in filas):
            continue
        x, y = 3*r+2, 3*(r+(1 << plazo))+2
        menor = y-x
        for _ in range(plazo):
            x, y = paso(x), paso(y)
            menor = min(menor, y-x)
        k = 1
        while menor*3**k < 1 << (plazo+k+1):
            k += 1
        hist[k] += 1
    print("Contraste físico, plazo y clases", plazo, sum(hist.values()))
    return hist


def imprimir(nombre, valor):
    print(nombre, valor, 'por millón entre', floor(10**6*valor),
          'y', ceil(10**6*valor))


def verificar(hasta):
    filas = clases(12)
    cubre = imagen(filas)
    assert cubre == Fraction(19, 54)
    limite = minimo(filas)/108+Fraction(845, 1024)*cubre
    assert limite == Fraction(37325018586887, 128536820158464)
    imprimir("Límite", limite)
    # (1+√3)/(2√2)<483/500 y √3/(2(1-1/√6))<3/2.
    razon = Fraction(483, 500)
    assert 4*razon**2 > 2 and (4*razon**2-2)**2 > 3
    assert Fraction(9, 2)**2 > 18
    anterior = Fraction(1)
    for d, estados in sobrevivientes(comienzo(filas), hasta):
        if d not in (12, 14, 16, 32, 64, 128, 256, hasta):
            continue
        if d <= 16:
            hist = Counter()
            for (_, k), n in estados.items():
                hist[k] += n
            assert hist == contraste(filas, d)
        valor = limite+exceso(estados, d)
        assert limite < valor < anterior
        assert valor-limite < Fraction(3, 2)*razon**(d-2)
        anterior = valor
        imprimir("Plazo "+str(d), valor)
    # Fila de 14, rama y múltiplo de cuatro.
    assert 3**7*(70120+4) < 2**10*(175100+1)
    assert 3**7*78732 < 2**10*196608
    assert 3**8*78732 > 2**11*196608
    assert 3**8*(70120+4) > 2**11*(175100+1)
    print("Fracción de la rama fuera de imagen y con descenso a 16",
          Fraction(35, 54)-Fraction(25, 54*3**7))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 16:
        parser.error('El contraste físico exige llegar al paso 16')
    verificar(args.hasta)
