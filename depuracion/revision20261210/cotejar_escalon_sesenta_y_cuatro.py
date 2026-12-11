"""Extrae las clases de borde del certificado universal y verifica sus relojes."""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from cotejar_cobertura_ternaria_adaptativa import certificar
from cotejar_una_progresion_suficiente import paso


@dataclass(frozen=True)
class Clase:
    inicio: int
    periodo: int
    origen: int
    salto: int


def tabla():
    filas = []

    def recoger(x, periodo, origen, reloj, palabra, llegada, pendiente):
        salto = pendiente * periodo
        assert salto.denominator == 1
        if pendiente == 64:
            assert (origen - 64*x, reloj, palabra, llegada, x % 12) == (35, 2, (6,), 8, 7)
        else:
            assert pendiente < 64 and origen < 64*x
        assert 0 < x < periodo and origen > 0 and salto % 24 == 0
        filas.append(Clase(x, periodo, origen, int(salto)))

    certificar(65, 5, 18, 16, revisar_clase=recoger)
    assert len(filas) == 8384
    return filas


def borde(filas):
    criticas = [f for f in filas if f.salto == 64*f.periodo]
    periodo = lcm(*(f.periodo for f in criticas))
    restos = {r for f in criticas for r in range(f.inicio, periodo, f.periodo)}
    assert Fraction(len(restos), periodo) == sum(Fraction(1, f.periodo) for f in criticas)
    for primo in (2, 3):
        while periodo % primo == 0:
            reducidos = {r % (periodo // primo) for r in restos}
            if len(reducidos)*primo != len(restos):
                break
            periodo //= primo
            restos = reducidos
    assert (periodo, len(restos)) == (26244, 236)
    cilindros = {81: (40, 67), 243: (187,), 729: (106, 151, 313, 556),
                 2187: (1321, 1366, 2095), 6561: (2050, 6424)}
    descritos = {r for r in range(7, periodo, 12)
                 if any(r % modulo in valores for modulo, valores in cilindros.items())}
    assert restos == descritos
    return periodo, restos


def trayectoria(n, pasos):
    valores = [n]
    for _ in range(pasos):
        valores.append(paso(valores[-1]))
    return valores


def comprobar(limite):
    filas = tabla()
    periodo, restos = borde(filas)
    masa = Fraction(len(restos), periodo)
    assert masa == Fraction(59, 6561)
    for b in range(7, limite + 1, 12):
        camino = trayectoria(64*b+35, 8)
        assert min(camino) > b and camino[-1] == trayectoria(b, 2)[-1]
    for n in (3, 27, 51):
        assert 1 in trayectoria(n, 120)
    for n in range(1, limite+1):
        if n % 3:
            assert paso(n) % 3
    print(f'Borde E: {len(restos)} residuos módulo {periodo}, densidad {masa}.')
    print(f'Entre los orígenes de 3 mod 24, la proporción de 64E+35 es {masa*24/64}.')
    print(f'Prefijos físicos de los b≡7 mod 12 hasta {limite}, invariancia y bases 3, 27, 51 comprobados.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--hasta', type=int, required=True)
    args = ap.parse_args()
    if args.hasta < 7:
        ap.error('Se necesita un límite de al menos siete.')
    comprobar(args.hasta)
