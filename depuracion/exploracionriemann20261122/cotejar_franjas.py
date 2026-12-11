"""Cotejo finito de Perdices en franjas. Python estándar y aritmética entera."""
import argparse
from fractions import Fraction


def atajo(x):
    return (3*x+1)//2 if x%2 else x//2


def pasos_reales(inicio, largo):
    valores = [inicio]
    for _ in range(largo):
        valores.append(atajo(valores[-1]))
    return valores


def censar(tope):
    # Todas las semillas, incluidos los extremos y el ciclo de 1.
    maximo = (0, 0, 0)
    for base in range(1, tope+1):
        k = (2*base).bit_length()
        vivos = [(x, 0) for x in range(base, 3*base+1)]
        for j in range(1, k+1):
            vivos = [(atajo(x), 2*palabra+x%2) for x, palabra in vivos
                     if base <= atajo(x) <= 3*base]
            assert len({p for _, p in vivos}) <= j+1
            assert len({x for x, _ in vivos}) == len(vivos)
        assert len(vivos) <= k+1
        for inicio in range(base, 3*base+1):
            x = inicio
            vistos = set()
            while base <= x <= 3*base and x not in vistos:
                vistos.add(x)
                x = atajo(x)
            largo = len(vistos)-1
            assert largo <= 2*k
            if largo > maximo[0]:
                maximo = (largo, base, inicio)
    print(f'Franjas [X,3X], X=1..{tope}. Máximo (pasos, X, inicio): {maximo}')


def ejemplo(k):
    # La paridad de T^j cambia al sumar 2^j a la semilla.
    residuo = 0
    valor = 0
    tres = 1
    for j in range(k):
        bit = int(tres < 2**(j+1))
        if valor%2 != bit:
            residuo += 2**j
            valor += tres
        assert valor%2 == bit
        valor = atajo(valor)
        tres *= 3**bit
    n = 2*k*2**k + residuo
    valores = pasos_reales(n, k)
    assert len(set(valores)) == k+1 and min(valores) == n and max(valores) < 3*n
    return n, max(valores)


def capas(base, razon, k):
    # Modelo homogéneo independiente. Fase inicial fija, sin el +1.
    caminos = {0: 1}
    niveles = []
    potencia = 1
    primero = 0
    for j in range(k+1):
        dos = 2**j
        while base*potencia < dos:
            potencia *= 3
            primero += 1
        # potencia es la primera potencia de tres admisible (base en [1,3)).
        inferior = primero
        opciones = []
        while base*3**inferior <= razon*dos:
            opciones.append(inferior)
            inferior += 1
        if j:
            caminos = {v: caminos.get(v, 0)+caminos.get(v-1, 0) for v in opciones}
        niveles.append(len(opciones))
    assert set(niveles) <= {1, 2}
    assert all(niveles[j:j+3] != [2, 2, 2] for j in range(k-1))
    ambiguos = niveles.count(2)
    parejas = sum(a == b == 2 for a, b in zip(niveles, niveles[1:]))
    cota = 2**(ambiguos-2*parejas) * 3**parejas
    assert 0 < sum(caminos.values()) <= cota
    return ambiguos, parejas, sum(caminos.values()).bit_length()


def ln_acotado(x):
    z = (x-1)/(x+1)
    assert 0 < z < 1
    terminos = 36
    inferior = sum(2*z**(2*i+1)/(2*i+1) for i in range(terminos))
    return inferior, inferior + 2*z**(2*terminos+1)/((2*terminos+1)*(1-z*z))


def exponente(razon):
    l2, u2 = ln_acotado(Fraction(2))
    l3, u3 = ln_acotado(Fraction(3))
    lr, ur = ln_acotado(razon/3)
    d0, d1 = lr/u3, ur/l3
    a0, a1 = 1-u2/l3, 1-l2/u3
    b0, b1 = l3/u2-1, u3/l2-1
    assert a1 < d0 < d1 < 1-a1 and 0 < b0 < b1 < 1
    return b0*d0+(1-b0)*a0, b1*d1+(1-b1)*a1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tope', type=int, default=256)
    parser.add_argument('--pasos', type=int, default=128)
    args = parser.parse_args()
    if args.tope < 1 or args.pasos < 1:
        parser.error('Los parámetros deben ser positivos.')
    censar(args.tope)
    for k in range(1, args.pasos+1):
        n, pico = ejemplo(k)
        if k in {4, 10, args.pasos}:
            print(f'{k} pasos construidos y distintos. X={n}, pico={pico}.')
    for k in (12, 50, 256):
        print(f'Capas, k={k}, R=23/4 (ambiguas, pares, bits del conteo):',
              capas(Fraction(4, 3), Fraction(23, 4), k))
    medio = Fraction(1, 2)
    assert exponente(Fraction(23, 4))[1] < Fraction(499588, 10**6)
    assert exponente(Fraction(57544, 10000))[1] < medio
    assert exponente(Fraction(57545, 10000))[0] > medio
    print('Cotas racionales: H(23/4)<0,499588; 5,7544<R*<5,7545.')


if __name__ == '__main__':
    main()
