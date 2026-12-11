"""Clasifica las entradas menores en los diez cilindros tras el descarte a profundidad uno."""
import argparse
from collections import Counter

CILINDROS = [(243, 187), (729, 106), (729, 151), (729, 313), (729, 556),
             (2187, 1321), (2187, 1366), (2187, 2095), (6561, 2050), (6561, 6424)]


def cubierto(b, periodo, profundidad):
    extra = 6 if profundidad == 3 else 7
    for i, valor, incremento in [(0, b, periodo), (1, (3*b+1)//2, 3*periodo//2)]:
        ramas = [(valor, incremento, 0, 0)]
        for sitio, paso, pares, impares in ramas:
            if sitio < b:
                assert paso <= periodo
                return True
            assert paso >= periodo
            if pares < profundidad:
                ramas.append((2*sitio, 2*paso, pares+1, impares))
            if impares < i+extra and (i == 0 or pares > 0):
                assert paso % 9 == 0
                if sitio % 9 in (2, 8):
                    ramas.append(((2*sitio-1)//3, 2*paso//3, pares, impares+1))
    return False


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--profundidad", type=int, choices=(3, 4), required=True)
    profundidad = argumentos.parse_args().profundidad
    periodo = 4 * 3**(5 + profundidad)
    for modulo, resto in CILINDROS:
        conteo = Counter()
        for b in range(7, periodo, 12):
            if b % modulo != resto:
                continue
            hallado = cubierto(b, periodo, profundidad)
            esperado = b % 6561 in (2050, 6424) or (
                profundidad == 4 and b % 6561 in (4075, 6262))
            assert hallado == esperado
            conteo[hallado] += 1
        print(resto, conteo[True], conteo[False])
