"""Cotejo entero de la ocupación, los cruces y los retornos de Perdices."""
import argparse
from fractions import Fraction
from itertools import product

from cotejar_franjas import ejemplo, pasos_reales


def potencias(limite):
    valor = 1
    while valor < limite:
        valor *= 3
    return valor


def referencias(m):
    # Muestreo interior de cada celda en la coordenada 3^fase.
    fases = sorted(Fraction(potencias(2**j), 2**j) for j in range(m+1))
    assert len(set(fases)) == m+1 and fases[0] == 1
    palabras = set()
    for izquierda, derecha in zip(fases, fases[1:]+[3]):
        fase = (izquierda+derecha)/2
        palabra = []
        for _ in range(m):
            fase *= 2
            bit = int(fase >= 3)
            fase /= 3**bit
            palabra.append(bit)
        palabras.add(tuple(palabra))
    assert len(palabras) == m+1
    return sorted(palabras)


def distribuir(palabra, inicial):
    # Cada llegada al nivel cero recibe peso entero 5; las restantes reciben 1.
    niveles = {inicial: 1}
    for bit in palabra:
        siguientes = {}
        for nivel, cantidad in niveles.items():
            for destino in (nivel-bit, nivel+1-bit):
                peso = 5 if destino == 0 else 1
                siguientes[destino] = siguientes.get(destino, 0) + peso*cantidad
        niveles = siguientes
    return sum(niveles.values())


def enumerar(palabra, inicial):
    total = 0
    for paridades in product((0, 1), repeat=len(palabra)):
        nivel = inicial
        interiores = 0
        for salida, base in zip(paridades, palabra):
            nivel += salida-base
            interiores += nivel == 0
        total += 5**interiores
    return total


def certificar():
    for m in range(1, 7):
        for palabra in referencias(m):
            for h in range(-m-1, m+2):
                assert distribuir(palabra, h) == enumerar(palabra, h)
    m = 18
    maximo = max(distribuir(palabra, h) for palabra in referencias(m)
                 for h in range(-m, m+1))
    assert maximo == 50419217803648 and 2**m <= maximo
    assert maximo**8 < 2**(4*m)*5**(7*m)
    assert 100**100 < 2**50*11**11*89**89
    assert 2**28*40**42 < 2**35*39**41
    print(f'{m+1} referencias de {m} pasos, 37 niveles por referencia. Numerador máximo {maximo}.')
    print('Enumeración directa hasta 6 pasos. Certificados enteros de 1/8, 11/100 y 1/70.')


def visitas_construidas(k):
    n, _ = ejemplo(k)
    valores = pasos_reales(n, k)
    dentro = [2*n <= x < 6*n for x in valores]
    entradas = sum(not a and b for a, b in zip(dentro, dentro[1:]))
    techo = 0
    tres = 1
    while tres < 2**(k+1):
        techo += 1
        tres *= 3
    assert not any(a and b for a, b in zip(dentro, dentro[1:]))
    assert entradas == k+1-techo
    return entradas


def separaciones(q):
    tres = 1
    exponente = 0
    for h in range(1, q):
        if tres < 2**h:
            exponente += 1
            tres *= 3
        centro = 2**(2*q*h)
        assert 3**(2*q*(exponente-1)+1) < centro < 3**(2*q*exponente-1)
    k = q-1
    n, _ = ejemplo(k)
    entradas = sorted(x for x in pasos_reales(n, k) if 2*n <= x < 6*n)
    distancia = min(b-a for a, b in zip(entradas, entradas[1:]))
    assert 4*q*distancia >= n and (len(entradas)-1)*distancia <= n
    print(f'Q={q}: {len(entradas)} entradas, hueco mínimo entre n/(4Q) y n/(entradas−1).')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pasos', type=int, default=192)
    args = parser.parse_args()
    if args.pasos < 1:
        parser.error('El número de pasos debe ser positivo.')
    certificar()
    for q in (8, 19, 65, 84):
        separaciones(q)
    for k in range(1, args.pasos+1):
        cuenta = visitas_construidas(k)
        if k in {10, args.pasos}:
            print(f'Trayecto construido, {k} pasos: {cuenta} entradas desde fuera en [2n,6n).')


if __name__ == '__main__':
    main()
