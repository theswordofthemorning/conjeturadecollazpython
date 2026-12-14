"""Dos criterios sobre y=9**k*u-5 congruente con 4 módulo 64."""
import argparse
from fractions import Fraction
from itertools import product


def atajo(n):
    return (3*n + 1)//2 if n % 2 else n//2


def avanzar(n, pasos):
    for _ in range(pasos):
        n = atajo(n)
    return n


def predecir(k, u):
    v = 9**(k-1)*u
    assert v % 64 == 1
    if v % 128 == 1:
        return 7, 2**(2*k+1)*u-1, 2*k+1, 'A'
    t = (v-65)//128
    a = 27*t+14
    s = (a & -a).bit_length()-1
    if pow(3, s, 4)*(a >> s) % 4 == 3:
        return 9+s, 8**(k-1)*u-7, 3*k-3, 'B'
    return 9+s, 2**(2*k-1)*u-1, 2*k-1, 'C'


def contrastar(k, u, plazo, extras):
    n = 8**k*u-5
    y = avanzar(n, 3*k)
    assert y == 9**k*u-5 and y % 64 == 4
    i, m, j, regla = predecir(k, u)
    assert 0 < 8*m < n
    assert avanzar(n, 3*k+i) == avanzar(m, j+i)
    if i:
        assert avanzar(y, i-1) != avanzar(m, j+i-1)
    if regla != 'A':
        z = avanzar(y, 7)
        b = avanzar(8**(k-1)*u-7, 3*k-3+7)
        c = avanzar(2**(2*k-1)*u-1, 2*k-1+7)
        assert 3*(b+1) == z+1 and c+1 == 3*(z+1)
        assert avanzar(z, i-8) not in (avanzar(b, i-8), avanzar(c, i-8))
    # Decisión de descenso para TODOS los incrementos u + 2**plazo * b.
    pendiente = 9**k << plazo
    x = y
    baja = False
    for _ in range(plazo):
        pendiente = pendiente*(1+2*(x % 2))//2
        x = atajo(x)
        if not baja:
            assert (x < n) == (pendiente < (8**k << plazo)), (k, u, plazo)
            baja = x < n
    if extras:
        # Búsqueda original en las cuatro fases, sin predecir al visitante.
        recibido = False
        for g in (1, 5, 7, 10):
            for l in range(3*k+1):
                if not 0 < 2**l-g < 8**k-5:
                    continue
                alumno = 2**l*u-g
                salto = 1 << (l+plazo)
                if avanzar(alumno, l+plazo) != x:
                    continue
                if avanzar(alumno+salto, l+plazo) == x+pendiente:
                    recibido = True
                    break
            if recibido:
                break
        assert recibido == (i <= plazo), (k, u, plazo, recibido, i)
    return baja, i <= plazo


def tablero(k, plazo, extras):
    modulo = 1 << plazo
    universo = set(range(4, modulo, 64))
    formula, visita = set(), set()
    for r in sorted(universo):
        u = ((r+5)*pow(9, -k, modulo)) % modulo
        f, v = contrastar(k, u, plazo, extras)
        if f:
            formula.add(r)
        if v:
            visita.add(r)
    copa = {r for r in visita if (r ^ (modulo//2)) in visita}
    assert copa == visita
    N = len(universo)
    f, c, ambos, nuevos, huecos = (Fraction(len(s), N) for s in
        (formula, copa, formula & copa, copa-formula, universo-(formula | copa)))
    assert c == 1-Fraction(1, 2**(plazo-7))
    assert f+c == 1+ambos-huecos
    print(k, plazo, N, f, c, f+c, ambos, nuevos, huecos, ambos-f*c)
    if plazo == 9:
        print("  F", sorted(formula), "C", sorted(copa), "faltan", sorted(universo-(formula | copa)))


def bordes(maximo):
    # Se prescribe la valoración y la elección del testigo sin truncar el reloj.
    for k, s, impar in product((4, 6, 17, 23, 100), range(maximo+1), (1, 3)):
        modulo = 4 << s
        t = ((impar*2**s-14)*pow(27, -1, modulo)) % modulo
        u = ((128*t+65)*pow(9, 1-k, 128*modulo)) % (128*modulo)
        i, m, j, rama = predecir(k, u)
        assert (i, rama) == (9+s, 'B' if pow(3, s, 4)*impar % 4 == 3 else 'C')
        n = 8**k*u-5
        assert 0 < 8*m < n and avanzar(n, 3*k+i) == avanzar(m, j+i)
        assert avanzar(n, 3*k+i-1) != avanzar(m, j+i-1)
    print("Bordes prescritos:", 10*(maximo+1))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vueltas', type=int, nargs='+', required=True)
    parser.add_argument('--plazos', type=int, nargs='+', required=True)
    parser.add_argument('--valoracion', type=int, required=True)
    parser.add_argument('--comparar-nueve', action='store_true')
    args = parser.parse_args()
    if min(args.vueltas) < 4 or min(args.plazos) < 8 or args.valoracion < 0:
        parser.error('Se requieren k≥4, plazo≥8 y valoración no negativa')
    print("k plazo clases F C suma intersección ganancia huecos diferencia_con_independencia")
    for k, h in product(args.vueltas, args.plazos):
        tablero(k, h, args.comparar_nueve and h == 9)
    bordes(args.valoracion)
