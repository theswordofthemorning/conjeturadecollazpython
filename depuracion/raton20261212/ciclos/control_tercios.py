"""Rotación de un tercio, constantes racionales y columnas de palabras primitivas."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import ceil, floor

from control_giros import M, ciclo, logaritmo, plazo


CORTES = (68915190853568049, 630118245525664765, 2451557791249091011)
VECINOS = (
    (59033663010015725, 111738283365989051,
     9881527843552324, 18703649781725889, Fraction(170, 10**19)),
    (CORTES[0], 130441933147714940,
     561203054672096716, 1062239114963445409, Fraction(17, 10**19)),
    (CORTES[1], 1192681048111160349,
     1821439545723426246, 3447601211185766107, Fraction(45, 10**20)),
    (CORTES[2], 4640282259296926456,
     38594806414459791411, 73051835100639662947, Fraction(25, 10**21)),
)


def cotas(terminos):
    l2, u2 = logaritmo(2, terminos)
    l3, u3 = logaritmo(3, terminos)
    for limite, (a, b, c, d, delta) in zip((*CORTES, 2**64), VECINOS, strict=True):
        assert a*d-b*c == 1 and a+c >= limite
        assert 3*a*l2-b*u3 >= delta and 3*c*u2-d*l3 < 0
        print(f'l<{limite} | det=1 | brecha ≥ {delta}')
    assert 3**118 < 2**188
    assert plazo(15*67+188, 78) < 2**64
    assert 2**64 < 2**130*VECINOS[-1][-1]
    assert 2*2**64 < 3*M
    assert 236*u3+1 < 3*128*l2
    assert plazo(258, 74) < CORTES[1]
    assert (236-75)*u3+1 < 3*86*l2
    assert plazo(216, 78) < CORTES[-1]
    print(f'F(1193,78)={plazo(1193,78)} | F(258,74)={plazo(258,74)} | '
          f'F(216,78)={plazo(216,78)}')
    for inicio, limite, p, fila in zip((1, *CORTES[:2]), CORTES, (0, 69, 74), VECINOS[:3], strict=True):
        if p:
            assert plazo(258, p)+max(plazo(258, 39), 2*plazo(258, 77-p)) < inicio
        marcas = 79-p
        for k in range(79):
            for i in range(k+1):
                if plazo(258, i)+plazo(258, k-i) <= inicio:
                    continue
                marca = i if i <= 77-p else i-p
                assert 0 <= marca < marcas
                for j in range(i+1, k+1):
                    if marca == (j if j <= 77-p else j-p):
                        assert plazo(258, i)+plazo(258, j-i)+plazo(258, k-j) <= inicio
        superior = 3*marcas*86*19+Fraction(3*CORTES[-1]*9, 2**59)
        inferior = 27*M*fila[-1]
        assert superior < inferior
        print(f'{inicio}≤l<{limite} | {marcas} marcas por lado | {ceil(superior)} < {floor(inferior)}')


def comprobar_columnas(longitud):
    ciclos = fases = iguales = 0
    for l in range(1, longitud//3+1):
        for w in product((0, 1), repeat=3*l):
            if 3**sum(w) >= 2**(3*l) or any(w[i:]+w[:i] <= w for i in range(1, 3*l)):
                continue
            z, d = ciclo(w)
            assert d > 1
            ciclos += 1
            s = sum(a != b for a, b in zip(w, w[l:]+w[:l], strict=True))
            for i in range(3*l):
                fases += 1
                v = tuple(t%2 for t in z[i:]+z[:i])
                a, b, c = v[:l], v[l:2*l], v[2*l:]
                columnas = tuple(zip(a, b, c, strict=True))
                ab, bc, ca = [sum(t[j] != t[(j+1)%3] for t in columnas) for j in range(3)]
                assert ab+bc+ca == s == 2*sum(x+y+zeta in (1, 2) for x, y, zeta in columnas)
                assert s > 0 and min(ab, bc, ca) <= s//3
                iguales += min(ab, bc, ca) == 0
                assert abs(2*sum(a)-sum(b)-sum(c)) <= s-bc
                assert abs(sum(a)+sum(b)-2*sum(c)) <= s-ab
                for j, k in enumerate((ab, bc, ca)):
                    u, v0 = z[(i+j*l)%(3*l)], z[(i+(j+1)*l)%(3*l)]
                    assert l < plazo(max(u, v0).bit_length(), k)
    print(f'Períodos múltiplos de tres hasta {longitud} | {ciclos} ciclos racionales '
          f'positivos primitivos | {fases} fases | {iguales} con dos bloques iguales')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--terminos', type=int, required=True)
    parser.add_argument('--longitud', type=int, required=True)
    args = parser.parse_args()
    if not __debug__ or args.terminos < 1 or args.longitud < 3 or args.longitud%3:
        parser.error('Usar Python sin -O, términos positivos y longitud múltiplo positivo de tres')
    cotas(args.terminos)
    comprobar_columnas(args.longitud)


if __name__ == '__main__':
    main()
