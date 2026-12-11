"""Cotas exactas para los dos primeros orígenes en una rampa próxima a 1 módulo tres."""
import argparse
from array import array
from fractions import Fraction

from cotejar_una_progresion_suficiente import paso


def impares_hasta_uno(limite, plazo):
    pesos = array('i', [-1]) * (limite + 1)
    pesos[1] = 0
    for n in range(2, limite + 1):
        x, camino = n, []
        while x > limite or pesos[x] < 0:
            if len(camino) >= plazo:
                raise ValueError(f'El tramo sin certificar desde {n} excede {plazo} pasos.')
            camino.append(x)
            x = paso(x)
        peso = pesos[x]
        for x in reversed(camino):
            peso += x % 2
            if x <= limite:
                pesos[x] = peso
    return max(pesos)


def ramas_firmadas(horizonte):
    nivel, todas = [(1, 0)], []
    for _ in range(horizonte):
        nuevas = []
        for d, v in nivel:
            nuevas.append((2*d, v+1))
            if d != 1 and d % 3 == 1:
                nuevas.append(((2*d+1)//3, v))
        todas.extend(nuevas)
        nivel = nuevas
    assert all(1 < d <= 2**v for d, v in todas)
    assert len({d for d, _ in todas}) == len(todas)
    return todas


def por_avance(horizonte):
    todas = set()
    for d in range(2, (1 << horizonte) + 1):
        x, v = -d, 0
        for _ in range(horizonte):
            v += int(x % 2 == 0)
            x = paso(x)
            if x == -1:
                todas.add((d, v))
                break
    return todas


def cota(horizonte, limite, maximo, trits):
    ramas = ramas_firmadas(horizonte)
    comun = 3 ** horizonte
    suma = sum(((2 * 3**v - d) * 3**(horizonte-v))**2 for d, v in ramas)
    carga = Fraction(suma, comun**2)
    inicio = 2 * Fraction(9, 16)**(trits - maximo) + Fraction(1, limite)
    return Fraction(16, 9) * (inicio + carga/limite), len(ramas)


def subclase_con_visita(trits, horizonte):
    k = 3 ** (trits - 1)
    l = trits
    while 3**l <= 1 << (k + l):
        l += 1
    modulo = 3**l
    binario = 1 << horizonte
    resto = -pow(2, -k, modulo) % modulo
    assert resto % 3**trits == 1
    x = ((resto + 1) * pow(binario, -1, modulo) % modulo) * binario - 1
    if x < 2:
        x += modulo * binario
    for y in (x, x + modulo * binario):
        a = ((1 << l) * (((y << k) + 1)//modulo)) - 1
        assert 0 < a < y
        for _ in range(l+k):
            a = paso(a)
        assert a == y
    print(f'Excepción construida: J={trits}, H={horizonte}, k={k}, l={l}, '
          f'fracción de la subclase=3^({trits-l}).')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--horizontes', type=int, nargs='+', required=True)
    ap.add_argument('--semillas-hasta', type=int, required=True)
    ap.add_argument('--plazo', type=int, required=True)
    ap.add_argument('--trits', type=int, required=True)
    ap.add_argument('--excepciones', type=int, nargs='*', default=[])
    args = ap.parse_args()
    if min(args.horizontes) < 0 or min(args.semillas_hasta, args.plazo, args.trits) < 1:
        ap.error('Se requieren horizontes no negativos y parámetros positivos.')
    q = impares_hasta_uno(args.semillas_hasta, args.plazo)
    if args.trits <= max(1, q):
        ap.error(f'Se necesitan más de {max(1, q)} trits para esta cota.')
    print(f'Fuentes positivas hasta N={args.semillas_hasta} llegan a 1 con a lo sumo Q={q} impares.')
    escala = min(Fraction(args.semillas_hasta), Fraction(4, 3)**(args.trits - q))
    extra = 1
    while Fraction(3, 2)**extra <= 3*escala/8:
        extra += 1
    print(f'Todo tercer origen hasta (4x−1)/3 necesita al menos j+J+{extra} impares '
          f'en su primera cita, para J≥{args.trits} y cualquier horizonte.')
    for h in args.horizontes:
        if h <= 12:
            assert set(ramas_firmadas(h)) == por_avance(h)
        fallo, n = cota(h, args.semillas_hasta, q, args.trits)
        millon = -(-(1000000 * fallo.numerator) // fallo.denominator)
        print(f'H={h}, cortes firmados={n}, J={args.trits}, '
              f'fallo relativo ≤{fallo}, ≤{millon} por millón.')
    for j in args.excepciones:
        if j < 1:
            ap.error('El número de trits para la excepción debe ser positivo.')
        subclase_con_visita(j, max(args.horizontes))
