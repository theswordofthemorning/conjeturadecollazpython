"""Refina sólo los restos pendientes y verifica el enlace afín en cada hoja."""
import argparse
from functools import cache
from fractions import Fraction

from cotejar_una_progresion_suficiente import clases, origen, paso


def certificar(factor, horizonte, grado, divisiones, *, revisar_clase=None):
    exponentes = clases(2, 1, 0)

    @cache
    def modulo(s):
        return 3**(s+3)

    @cache
    def cabe(p, q):
        return (1 << max(p, 0)) * 3**max(q, 0) < factor * (1 << max(-p, 0)) * 3**max(-q, 0)

    @cache
    def inversa(s, a, p, q):
        e = exponentes[a % 27]
        if cabe(p+e+2, q-2):
            return (e,)
        if not s or not cabe(p+s+3, q-s-2):
            return None
        for d in range(1, divisiones+1):
            z, resto = divmod((a << d) - 1, 3)
            if resto or z % 3 == 0:
                continue
            camino = inversa(s-1, z % modulo(s-1), p+d, q-1)
            if camino is not None:
                return (d,) + camino
        return None

    @cache
    def cubre(s, a, h, p, q):
        if inversa(s, a, p, q) is not None:
            return True
        if not h:
            return False
        m = modulo(s)
        mitad = (m+1)//2
        return (cubre(s, (3*a+1)*mitad % m, h-1, p-1, q+1) and
                cubre(s, a*mitad % m, h-1, p-1, q))

    def testigo(x, s):
        y, impares = x, 0
        for j in range(horizonte+1):
            camino = inversa(s, y % modulo(s), -j, impares)
            if camino is not None:
                z = y
                for d in camino[:-1]:
                    z, resto = divmod((z << d) - 1, 3)
                    assert not resto and z > 0 and z % 3
                a = origen(2, camino[-1], z)
                total = 2 + sum(camino)
                assert 0 < a and a % 24 == 3
                recorrido = a
                for _ in range(total):
                    recorrido = paso(recorrido)
                assert recorrido == y
                return a, j, camino, total
            impares += y % 2
            y = paso(y)
        raise AssertionError(f'Falta la visita para {x}.')

    pendientes = sorted(exponentes)
    hojas = combinaciones = 0
    cubiertas = Fraction(0)
    pendiente_maxima = exceso = None
    max_j = max_reloj = 0
    resumen = []
    for s in range(grado+1):
        m = modulo(s)
        abiertas = []
        for a in pendientes:
            if not cubre(s, a, horizonte, 0, 0):
                abiertas.append(a)
                continue
            hojas += 1
            cubiertas += Fraction(3, 2*m)
            periodo = m << horizonte
            for k in range(1 << horizonte):
                x = a + k*m
                n, j, palabra, h = testigo(x, s)
                n2, j2, palabra2, _ = testigo(x+periodo, s)
                assert (j, palabra) == (j2, palabra2) and n < factor*x
                g = Fraction(n2-n, periodo)
                assert 0 < g < factor
                if revisar_clase is not None:
                    revisar_clase(x, periodo, n, j, palabra, h, g)
                margen = n - (factor-1)*x
                pendiente_maxima = g if pendiente_maxima is None else max(g, pendiente_maxima)
                exceso = margen if exceso is None else max(margen, exceso)
                max_j, max_reloj = max(max_j, j), max(max_reloj, h)
                combinaciones += 1
        resumen.append(len(abiertas))
        if not abiertas:
            break
        pendientes = [a + k*m for a in abiertas for k in range(3)]
    assert cubiertas == 1, f'Queda una fracción ternaria {1-cubiertas} sin certificar.'
    print(f'Restos aún abiertos al terminar cada grado: {resumen}.')
    print(f'Hojas ternarias={hojas}, clases binarias y ternarias={combinaciones}, masa relativa={cubiertas}.')
    print(f'Pendiente máxima={pendiente_maxima}, mayor n−{factor-1}x en primeros representantes={exceso}.')
    print(f'Reloj máximo de x={max_j}, del visitante={max_reloj}, cada origen elegido es <{factor}x.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    for nombre in ('factor', 'horizonte', 'grado', 'divisiones'):
        ap.add_argument('--'+nombre, type=int, required=True)
    args = ap.parse_args()
    if min(args.factor, args.divisiones) < 1 or min(args.horizonte, args.grado) < 0:
        ap.error('Se necesitan factor y divisiones positivos, horizonte y grado no negativos.')
    certificar(args.factor, args.horizonte, args.grado, args.divisiones)
