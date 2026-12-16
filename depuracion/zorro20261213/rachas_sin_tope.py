"""Un solo coste para todas las duraciones de la rama de entradas impares."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256

from cola_tres import cola
from visitas_tres import leer


def negativas(limite):
    pila = [(1, 0, 0)]
    vistos = set()
    while pila:
        z, i, r = pila.pop()
        if i:
            assert z % 2 and 1 < z <= 2**r and z not in vistos
            vistos.add(z)
            yield z, i, r
        if z % 3:
            inicio = 2 if i == 0 else int(z % 3 == 2)
            for b in range(inicio, limite-r, 2):
                u = (z << (b+1))+1
                assert u % 3 == 0
                pila.append((u//3, i+1, r+b))


def prefijo(x, p, r, fin, pesos):
    # Paso individual. Se deja de invertir al agotar el factor 3^p
    # o cuando el número de pares ya fuerza el presupuesto de cola.
    pila = [(x, p, r)]
    acumulado = 0
    while pila:
        u, e, j = pila.pop()
        if not e:
            assert 20 <= j <= fin
            acumulado += pesos[j-16]
        elif u % 3 == 0:
            continue
        elif j+e >= fin:
            assert j+e == fin
            acumulado += pesos[-e]
        else:
            pila.append((2*u, e, j+1))
            if u % 3 == 2:
                pila.append(((2*u-1)//3, e-1, j+1))
    return acumulado


def techo(ruta, salida, corte, profundidad):
    assert corte >= 13 and profundidad >= 12
    unidad = 10**12
    fin = 28

    def arriba(v):
        return -(-unidad*v//1)

    pesos = {l: arriba(cola(l, profundidad, 0)) for l in range(4, 13)}
    for p in range(1, 20):
        pesos[-p] = arriba(F(81, 4**12)*F(16, 15)**p)
    pagos = list(negativas(corte))
    print('Ramas por número de pares', sorted(Counter(r for z, i, r in pagos).items()))
    cortas = [(z, r) for z, i, r in pagos if r < 12]
    resto = sum(F(1, 4**r) for z, i, r in pagos if r >= 12)+F(1, 2**corte)
    print('Ramas de menos de doce pares y peso restante', len(cortas), resto)
    print('Costes en billonésimas', sorted(pesos.items()))
    altos = {p: arriba(F(81, 4**(p-16))*F(16, 15)**p*resto) if p >= 16 else
             arriba(81*4**(16-p)*F(16, 15)**p*resto) for p in range(13, 20)}
    print('Resto en billonésimas', sorted(altos.items()))
    peor = (0, 0)
    with salida.open('w', encoding='utf8') as f:
        for n, (x, p, _) in sorted(leer(ruta).items()):
            valores = []
            for y, e in ((x, p), (3*x+2, p+1)):
                assert 13 <= e <= 19
                directo = prefijo(y, e, 0, fin, pesos)
                desvios = sum(prefijo(((y+1) << r)-z, e, r, fin, pesos)
                              for z, r in cortas if r+e <= fin)
                # Si ya se superó el corte no se necesita abrir el árbol.
                desvios += sum(arriba(F(81, 4**(r+e-16))*F(16, 15)**e)
                               for z, r in cortas if r+e > fin)
                valores.extend([directo, desvios, altos[e]])
            peor = max(peor, (sum(valores), n))
            print(n, *valores, file=f)
    print('Mayor cota en billonésimas y padre', *peor)
    print('SHA-256', sha256(salida.read_bytes()).hexdigest())


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', required=True, type=Path)
    p.add_argument('--salida', required=True, type=Path)
    p.add_argument('--corte', required=True, type=int)
    p.add_argument('--profundidad', required=True, type=int)
    techo(**vars(p.parse_args()))
