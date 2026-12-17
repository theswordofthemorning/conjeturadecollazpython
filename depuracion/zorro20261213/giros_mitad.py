"""Órbitas racionales, masas de parada y márgenes de truncación para H/m<2."""
import argparse
from collections import Counter
from fractions import Fraction as Q


def giros(derecha):
    """Posición, mínimo, probabilidad de alcanzar el paso y de parar con éxito en él."""
    x = Q(3, 4) if derecha else Q(2, 3)
    minimo = Q(1)
    llega = Q(1)
    while True:
        minimo = min(minimo, x)
        if derecha:
            alto = 3*x > 2
            sigue = llega/(4 if alto else 8)
            para = sigue
            factor = Q(3, 4) if alto else Q(9, 8)
        else:
            alto = 4*x > 3
            sigue = llega/3
            para = sigue*(2 if alto else 1)
            factor = Q(2, 3) if alto else Q(4, 3)
        yield x, minimo, llega, para
        llega = sigue
        x *= factor


def ley(derecha, pasos):
    salida = Counter()
    g = giros(derecha)
    for _ in range(pasos):
        _, minimo, _, para = next(g)
        salida[minimo] += para
    _, _, pendiente, _ = next(g)
    salida[0] = 1-sum(salida.values())-pendiente
    return salida, pendiente


def unir(izquierda, derecha):
    """Combinar únicamente los casos resueltos. Las claves son q=1/mínimo."""
    masas = Counter()
    for x, a in izquierda.items():
        for y, b in derecha.items():
            s = max(x, y)
            if s:
                masas[1/s] += a*b
    return masas


def parcial(pasos):
    a, u = ley(False, pasos)
    b, v = ley(True, pasos)
    return unir(a, b), u+v-u*v


def atomo(q):
    """Masa exacta en q<2 agotando los dos mínimos hasta que ambos sean <1/q."""
    if not isinstance(q, Q) or not 1 <= q < 2:
        raise ValueError('Se requiere un racional en [1,2)')
    ramas = []
    for derecha in (False, True):
        s = Counter()
        for _, minimo, _, para in giros(derecha):
            if q*minimo < 1:
                break
            s[minimo] += para
        s[0] = 1-sum(s.values())
        ramas.append(s)
    return unir(*ramas)[q]


def intervalo(x, ancho, cifras):
    escala = 10**cifras
    return x*escala//1, -(-(x+ancho)*escala//1)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pasos', type=int, required=True)
    p.add_argument('--cifras', type=int, required=True)
    p.add_argument('--atomos', type=Q, nargs='*', default=[])
    a = p.parse_args()
    if min(a.pasos, a.cifras) < 1:
        p.error('Los parámetros deben ser positivos')
    for q in a.atomos:
        masa = atomo(q)
        print('q', q, 'activaciones', masa, 'terminales', q*masa/2)
    masas, error = parcial(a.pasos)
    print('intervalos en unidades de 10^(-%d)' % a.cifras)
    print('activaciones', intervalo(sum(masas.values()), error, a.cifras))
    print('terminales', intervalo(sum(q*p/2 for q, p in masas.items()), error, a.cifras))


if __name__ == '__main__':
    main()
