"""Atajo positivo. Contraste de clases afines con recorridos físicos."""
import argparse
from fractions import Fraction


def pasos(n, cantidad):
    for _ in range(cantidad):
        n = (3*n + 1)//2 if n % 2 else n//2
        yield n


def afin(k, r):
    # u=32b+r, b>=0, r impar de 1 a 31. Antes de esta cola no hay descenso.
    a, c = 8**k*32, 8**k*r - 5
    p, q = 9**k*32, 9**k*r - 5
    for i in range(1, 6):
        assert p % 2 == 0
        if q % 2:
            p, q = 3*p//2, (3*q+1)//2
        else:
            p, q = p//2, q//2
        # Ambos extremos dan el mismo veredicto en toda la semirrecta.
        assert (p <= a and q < c) or (p >= a and q >= c), (k, r, i)
        if q < c:
            return i
    return 6  # censura al quinto paso


def cifras(restos):
    for d in range(1, 6):
        if {x for x in range(0, 32, 2) if x % 2**d in
                {a % 2**d for a in restos}} == restos:
            return d-1  # el primer bit de y ya se conoce
    raise AssertionError(restos)


def primeros(k, u):
    if k <= 5:
        return 1
    if k <= 11 and u % 4 == 1:
        return 2
    if (k <= 8 and u % 8 == 7) or (k <= 17 and u % 8 == 5):
        return 3
    return 4


def comprobar_bajada(vueltas, maximo):
    print("k | descenso acumulado en pasos 1,2,3,4,5 | D, D+I, D+I+P (masa y bits libres)")
    for k in range(1, vueltas+1):
        funcion = {r: afin(k, r) for r in range(1, 32, 2)}
        for r, i in funcion.items():
            assert min(i, 4) == primeros(k, r)
        d = {(9**k*r-5) % 32 for r, i in funcion.items() if i <= 5}
        if k >= 21:
            assert d == ({0, 16} if k <= 23 else {0} if k <= 29 else set())
        i, p = {16}, {0}
        acumulado = [str(Fraction(sum(x <= j for x in funcion.values()), 16))
                     for j in range(1, 6)]
        print(k, *acumulado, '|', *(f"{Fraction(len(s), 16)}:{cifras(s)}"
                                   for s in (d, d | i, d | i | p)))
        for u in range(1, maximo+1, 2):
            n = 8**k*u - 5
            ruta = list(pasos(n, 3*k+5))
            assert min(ruta[:3*k]) > n and ruta[3*k-1] == 9**k*u - 5
            primera = next((j for j, x in enumerate(ruta[3*k:], 1) if x < n), 6)
            assert primera == funcion[u % 32]
    print("Recorridos de descenso:", vueltas*((maximo+1)//2))


def comprobar_visitas(vueltas, clases):
    for g, a, b, d in ((5, 3, 2, 4), (17, 11, 7, 8)):
        for k in range(1, vueltas+1):
            for bit in (0, 1):
                modulo = 2**(d+1)
                r = ((g + bit*2**d)*pow(3, -b*k, modulo)) % modulo
                for j in range(clases):
                    u = r + j*modulo
                    n = 2**(a*k)*u - g
                    if bit:
                        reloj = b*k - (1 if g == 5 else 3)
                        m = 2**reloj*u - 1
                    else:
                        reloj = a*k - (3 if g == 5 else 5)
                        m = 2**reloj*u - (5 if g == 5 else 41)
                    assert 0 < m < n
                    if g == 5:
                        assert 4*m <= n+1 and (k == 1 or 8*m < n)
                    else:
                        assert 32*m < n
                    mayor = list(pasos(n, a*k+d+1))
                    menor = list(pasos(m, reloj+d+1))
                    assert mayor[-2] % 2 == bit and mayor[-1] == menor[-1]
        print(f"Visitas desde −{g}:", 2*vueltas*clases)


if __name__ == '__main__':
    analizador = argparse.ArgumentParser(description=__doc__)
    analizador.add_argument('--vueltas', type=int, required=True)
    analizador.add_argument('--maximo', type=int, required=True)
    analizador.add_argument('--por-clase', type=int, required=True)
    args = analizador.parse_args()
    if min(args.vueltas, args.maximo, args.por_clase) < 1:
        analizador.error('Los tres límites deben ser positivos')
    comprobar_bajada(args.vueltas, args.maximo)
    comprobar_visitas(args.vueltas, args.por_clase)
