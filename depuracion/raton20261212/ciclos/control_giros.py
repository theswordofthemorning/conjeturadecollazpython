"""Comparaciones exactas para el teorema de los 82 desacuerdos de Camaleonas."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import ceil, floor, gcd


M = 1 << 71
LARGO = 630118245525664765
TOPE = 7354673373747273033
BANDAS = (
    (1 << 65, 7354673373747273033, 4640282259296926456,
     36143248623210700400, 22803850947114245497, Fraction(25, 10**21)),
    (TOPE, 630118245525664765, 397560349370386783,
     6724555128221608268, 4242721909926539673, Fraction(15, 10**20)),
    (LARGO, 206745572560704147, 130441933147714940,
     423372672964960618, 267118416222671843, Fraction(17, 10**19)),
)


def logaritmo(base, terminos):
    """Serie de -log(1-z), independiente de la suma sobre exponentes impares de Lean."""
    z = Fraction(base-1, base)
    suma = sum(z**i/i for i in range(1, terminos+1))
    return suma, suma+z**(terminos+1)/((terminos+1)*(1-z))


def plazo(b, s):
    total = 0
    for _ in range(s+1):
        total += b
        b = (65*b+40)//41
    return total


def comprobar_constantes(terminos):
    l2, u2 = logaritmo(2, terminos)
    l3, u3 = logaritmo(3, terminos)
    for limite, a, b, c, d, delta in BANDAS:
        assert a*d-b*c == 1 and a+c >= limite
        assert a*l2-b*u3 >= delta and c*u2-d*l3 < 0
        print(f'n<{limite} | determinante 1 | brecha ≥ {delta}')
    assert 3**41 < 2**65 and 3**40 < 2**64
    assert plazo(15*66+64, 80) < 1 << 65
    assert 3**66 < 2**105 and plazo(15*101+105, 132) < 1 << 100
    assert (1 << 65)/(3*BANDAS[0][-1]) < 1 << 129
    assert plazo(129+64, 80) < TOPE
    assert plazo(195, 75)+max(plazo(195, 40), 2*plazo(195, 4)) < LARGO
    print('Plazos B=195 |', ' | '.join(f's={s} da {plazo(195, s)}' for s in (4, 40, 75)))
    for etiquetas, delta in [(6, BANDAS[1][-1]), (81, BANDAS[2][-1])]:
        superior = 65*19*etiquetas+Fraction(9*TOPE, 1 << 59)
        inferior = 27*M*delta
        assert superior < inferior
        print(f'{etiquetas} etiquetas | 27·2^71·brecha < {ceil(superior)} y > {floor(inferior)}')
    # Bordes de los cargos. T se calcula aquí en los enteros.
    for frontera in (M, 3*M//2, 9*M//4, 1 << 130):
        for x in range(max(frontera-32, M), frontera+33):
            cobros = []
            for _ in range(3):
                if x < M:
                    break
                if x%2 and x < 1 << 130:
                    cobro = next(a for a in (4, 6, 9) if 9*M <= a*x)
                    assert cobro*x >= 9*M
                else:
                    cobro = 0
                cobros.append(cobro)
                x = paso(x, 1)
            assert sum(cobros) <= 19


def paso(z, d):
    return (3*z+d)//2 if z%2 else z//2


def pares_enteros(hasta, pasos):
    cantidad = repetidos = reuniones = 0
    for x in range(1, hasta+1):
        for y in range(x+1, hasta+1):
            a, b, s, p = x, y, 0, 0
            for i in range(1, pasos+1):
                s += (a-b) % 2
                p += a % 2
                a, b = paso(a, 1), paso(b, 1)
                cantidad += 1
                if not s:
                    assert (b-a) << i == 3**p*(y-x)
                    assert (y-x) % (1 << i) == 0 and (b-a) % (3**p) == 0
                    repetidos += 1
                if a == b:
                    reuniones += 1
                    break
                assert i < plazo(y.bit_length(), s)
    print(f'Pares 1..{hasta}, hasta {pasos} pasos | {cantidad} prefijos | {repetidos} sin desacuerdo | {reuniones} reuniones simultáneas')


def ciclo(palabra):
    # Transformación afín calculada de izquierda a derecha.
    a, b = 1, 0
    for i, bit in enumerate(palabra):
        if bit:
            a, b = 3*a, 3*b+(1 << i)
    d = (1 << len(palabra))-a
    g = gcd(b, d)
    z, d = b//g, d//g
    assert z > 0 and d > 0 and d%2
    sitios = []
    for bit in palabra:
        sitios.append(z)
        assert z%2 == bit
        z = paso(z, d)
    assert z == sitios[0] and len(set(sitios)) == len(sitios)
    return sitios, d


def ciclos_racionales(hasta):
    """Una rotación por collar primitivo positivo. Recorre después todos los giros propios."""
    ciclos = giros = pares = mitades = 0
    denominadores_uno = []
    pesos = set()
    for n in range(2, hasta+1):
        for w in product((0, 1), repeat=n):
            if 3**sum(w) >= 1 << n or any(w[i:]+w[:i] <= w for i in range(1, n)):
                continue
            z, d = ciclo(w)
            ciclos += 1
            if d == 1:
                denominadores_uno.append((n, min(z)))
            for h in range(1, n):
                v = w[h:]+w[:h]
                s = sum(a != b for a, b in zip(w, v, strict=True))
                assert s > 0 and s == 2*sum(a < b for a, b in zip(w, v, strict=True))
                pesos.add(s)
                giros += 1
                mitades += 2*h == n
                limite = 3**(s//2)
                for i in range(n):
                    a, b = z[i], z[(i+h)%n]
                    assert b+d <= limite*(a+d)
                    assert a+d <= limite*(b+d)
                    ancho = (max(a, b)+d-1).bit_length()
                    j = 0
                    while j<n and w[(i+j)%n] == w[(i+j+h)%n]:
                        j += 1
                    assert j < ancho
                    assert n < plazo(ancho, s)
                    if 2*h == n:
                        assert h < plazo(ancho, s//2)
                    pares += 1
    assert denominadores_uno == [(2, 1)]
    print(f'Longitudes 2..{hasta} | {ciclos} ciclos racionales positivos | {giros} giros | {mitades} medias vueltas')
    print(f'Comparaciones de fases {pares} | desacuerdos {sorted(pesos)} | enteros (periodo, mínimo) {denominadores_uno}')


def main():
    parser = ArgumentParser()
    parser.add_argument('--terminos', required=True, type=int)
    parser.add_argument('--longitud', required=True, type=int)
    parser.add_argument('--origenes', required=True, type=int)
    parser.add_argument('--pasos', required=True, type=int)
    args = parser.parse_args()
    if not __debug__ or min(args.longitud, args.origenes) < 2 or args.pasos < 1 or args.terminos < 240:
        parser.error('Usar Python sin -O con términos ≥240, longitud y orígenes ≥2 y pasos ≥1')
    comprobar_constantes(args.terminos)
    pares_enteros(args.origenes, args.pasos)
    ciclos_racionales(args.longitud)


if __name__ == '__main__':
    main()
