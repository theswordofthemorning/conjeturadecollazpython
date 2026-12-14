"""Cotejo con enteros y Fraction de los límites de la rotación de media vuelta."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import ceil, floor

from control_giros import M, ciclo, logaritmo, plazo


CORTES = (418431909043184456, 630118245525664765, 3992395809636468899)
EXCEPCION = 7354673373747273033
BANDAS = (
    (2**66, 61569546308563323633, 77692117359936589403,
     18071624311605350200, 22803850947114245497, Fraction(2, 10**21)),
    (10**19, EXCEPCION, 9280564518593852912,
     18071624311605350200, 22803850947114245497, Fraction(5, 10**20)),
    (10**19, CORTES[2], 5037842608667313239,
     3362277564110804134, 4242721909926539673, Fraction(17, 10**20)),
    (CORTES[2], CORTES[1], 795120698740773566,
     3362277564110804134, 4242721909926539673, Fraction(3, 10**19)),
    (CORTES[1], CORTES[0], 528002282518101723,
     211686336482480309, 267118416222671843, Fraction(19, 10**19)),
    (CORTES[0], 206745572560704147, 260883866295429880,
     211686336482480309, 267118416222671843, Fraction(35, 10**19)),
)


def comprobar_bandas(terminos):
    l2, u2 = logaritmo(2, terminos)
    l3, u3 = logaritmo(3, terminos)
    assert 81*u3+1 < 130*l2 and 2**66 < 3*M
    for limite, a, b, c, d, delta in BANDAS:
        assert a*d-b*c == 1
        assert 2*a*l2-b*u3 >= delta and 2*c*u2-d*l3 < 0
        if limite > a+c:
            assert a+c == EXCEPCION and (b+d)%2 == 0
            assert limite <= min(a+2*c, 2*a+c)
            # Aquí la cota reforzada fallaría sin exigir q impar.
            assert 0 < 2*(a+c)*l2-(b+d)*u3 < 2*(a+c)*u2-(b+d)*l3 < delta
        print(f'l<{limite} | det=1 | brecha ≥ {delta}' +
              (' si l<7354673373747273033 o q impar' if limite > a+c else ''))
    assert 2**67 < 3*2**135*BANDAS[0][-1]
    assert 2*10**19 < 3*2**130*BANDAS[1][-1]
    assert plazo(200, 81) < 10**19
    assert plazo(195, 80) < EXCEPCION < plazo(195, 81)
    for exponente, k, r in [(66, 81, 129), (100, 132, 210)]:
        bits = 15*(exponente+2)+r
        assert 3**k < 2**r and plazo(bits, k) < 2**exponente
        print(f'l≥2^{exponente} | F({bits},{k})={plazo(bits,k)} < 2^{exponente}')


def comprobar_marcas():
    # Se prueban todos los conteos acumulados en los cortes inclusivos.
    # Para el primer intervalo se retienen los 82 conteos sin plegar.
    for inicio, p, banda in zip((1, *CORTES), (0, 74, 75, 79), BANDAS[:1:-1], strict=True):
        cupo = 82-p
        admisibles = 0
        for k in range(82):
            for i in range(k+1):
                if plazo(195, i)+plazo(195, k-i) <= inicio:
                    continue
                marca = i if i <= 80-p else i-p
                assert 0 <= marca < cupo
                admisibles += 1
                for j in range(i+1, k+1):
                    if (j if j <= 80-p else j-p) == marca:
                        assert plazo(195, i)+plazo(195, j-i)+plazo(195, k-j) <= inicio
        if p:
            assert plazo(195, p)+max(plazo(195, 40), 2*plazo(195, 80-p)) < inicio
        inferior = 27*M*banda[-1]
        superior = 2*cupo*65*19 + Fraction(2*10**19*9, 2**59)
        assert superior < inferior
        print(f'{inicio}≤l<{banda[0]} | {admisibles} pares (k,i) admisibles | '
              f'{cupo} marcas por lado | {ceil(superior)} < {floor(inferior)}')


def comprobar_ciclos(longitud):
    ciclos = fases = 0
    enteros = []
    for l in range(1, longitud//2+1):
        for w in product((0, 1), repeat=2*l):
            q = sum(w)
            if 3**q >= 2**(2*l) or any(w[i:]+w[:i] <= w for i in range(1, 2*l)):
                continue
            z, d = ciclo(w)
            ciclos += 1
            if d == 1:
                enteros.append((2*l, min(z)))
            k = sum(a != b for a, b in zip(w[:l], w[l:], strict=True))
            assert k > 0 and k%2 == q%2
            for i in range(2*l):
                fases += 1
                v = tuple(t%2 for t in z[i:]+z[:i])
                a, b = sum(v[:l]), sum(v[l:])
                assert abs(a-b) <= k and a+b == q
                assert sum(v[j] != v[(j+l)%(2*l)] for j in range(2*l)) == 2*k
                assert sum(v[j] != v[j+l] for j in range(l)) == k
                assert l < plazo(max(z[i], z[(i+l)%(2*l)]).bit_length(), k)
    assert enteros == [(2, 1)]
    print(f'Períodos pares 2..{longitud} | {ciclos} ciclos racionales positivos primitivos | '
          f'{fases} fases | sólo 1,2 es entero')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--terminos', type=int, required=True)
    parser.add_argument('--longitud', type=int, required=True)
    args = parser.parse_args()
    if args.terminos < 1 or args.longitud < 2 or args.longitud%2:
        parser.error('Se requieren términos positivos y longitud par ≥ 2')
    if not __debug__:
        parser.error('Ejecutar sin -O para conservar las comprobaciones')
    comprobar_bandas(args.terminos)
    comprobar_marcas()
    comprobar_ciclos(args.longitud)


if __name__ == '__main__':
    main()
