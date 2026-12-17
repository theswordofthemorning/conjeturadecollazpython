"""Cargas de cambio de color. Control entero de las rutas y del margen del nivel 20."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import factorial, gcd, lcm
from pathlib import Path

from control_vecinas_lazo import paso


BASE = Path(__file__).resolve().parent


def rutas(nombre, modulo, resto, desfase):
    pendientes = []
    cocientes = []
    clases = []
    for fila in (BASE/nombre).read_text().splitlines():
        x, y, palabra = fila.split()
        a, b = int(x), int(y)
        assert 0 < b <= a
        pendientes.append((a, b))
        u, v = Fraction(b), Fraction(a+b)
        for i in palabra:
            p, q = paso(u, i), paso(v, i)
            assert 0 < p < q and p.denominator == q.denominator == 1
            if int(i) >= 6:
                t, s = int(min(p, u)), int(min(q, v))
                assert s > t and s % modulo == t % modulo == resto
                clases.append(((s-t)//modulo, (t-resto)//modulo))
                if desfase is None:
                    cocientes.extend([Fraction(s-t, a), Fraction(t, b)])
                else:
                    cocientes.extend([Fraction(s-t, 2*a), Fraction(t, 2*b-desfase)])
            u, v = p, q
        d = desfase or 0
        assert (u, v) == (2*b-d, 2*(a+b)-d)
    corte = lcm(*(a for a, _ in pendientes))
    todos = sorted(i for a, b in pendientes for i in range(b, corte+1, a))
    assert todos == [i for i in range(1, corte+1) if desfase is not None or i % 12 == 11]
    print(nombre, len(pendientes), len(clases), min(cocientes), max(cocientes))
    return clases, min(cocientes), max(cocientes)


def carga(clases):
    # Las posiciones compatibles determinan un resto por cada primo.
    # Basta maximizar sobre los restos observados con mayor valoración activa.
    posiciones = Counter()
    for modulo, r in clases:
        dos = modulo & -modulo
        tres = modulo//dos
        cociente = tres
        while cociente % 3 == 0:
            cociente //= 3
        assert cociente == 1
        posiciones[dos, r % dos, tres, r % tres] += 1
    izq = {(d, i) for d, i, _, _ in posiciones}
    der = {(t, j) for _, _, t, j in posiciones}
    return max(sum(n for (a, r, b, s), n in posiciones.items()
                   if d % a == t % b == 0 and i % a == r and j % b == s)
               for d, i in izq for t, j in der)


def repartir(clases):
    grupos = []
    for a, b in sorted(clases):
        for grupo in grupos:
            if all((b-y) % gcd(a, x) for x, y in grupo):
                break
        else:
            grupo = []
            grupos.append(grupo)
        grupo.append((a, b))
    assert sorted(c for grupo in grupos for c in grupo) == sorted(clases)
    return grupos


def emitir(destino, hijas, puente):
    codigo = ['import CargaCola', 'namespace CargaCola',
              'set_option maxHeartbeats 6000000', 'set_option maxRecDepth 4096']
    for nombre, grupos in (('hijas', hijas), ('puente', puente)):
        codigo.extend([f'def {nombre} : List (List Clase) := {grupos}',
                       f'theorem limite_{nombre} (k : Nat) :',
                       f'    ({nombre}.flatten.filter (recibe k)).length ≤ {len(grupos)} := by',
                       f'  have e : {nombre}.all disjuntas=true := by decide +kernel',
                       f'  exact carga e k',
                       f'#print axioms limite_{nombre}'])
    destino.write_text('\n'.join(codigo+['end CargaCola', '']), encoding='utf-8')


def verificar(destino=None):
    pares, lp, hp = rutas('banda_once_20261215.txt', 12, 11, 0)
    impares, li, hi = rutas('dos_hijas_20261215.txt', 12, 11, 1)
    puente, l, h = rutas('puente_lazos_20261217.txt', 24, 19, None)
    assert min(lp, li) >= Fraction(1, 16) and max(hp, hi) <= 6144
    assert l >= 3 and h <= 1157
    c1, c2 = carga(pares+impares), carga(puente)
    grupos1, grupos2 = repartir(pares+impares), repartir(puente)
    assert c1 == len(grupos1) == 27 and c2 == len(grupos2) == 4
    if destino:
        emitir(destino, grupos1, grupos2)
    print('cargas, producto, coste por índice', c1, c2, c1*c2, 6144*1157)
    d, k, margen = 2**24, 8387342, 62151264
    for base, a in zip([Fraction(1, 4), Fraction(3, 4), Fraction(3, 2)],
                       [4751659, 12912955, 24264030]):
        assert a**100 <= d**100*base**91 < (a+1)**100
    print('Tres factores de nivel 20 comprobados por potencias enteras')
    holgura = 50000000*margen-21*(d*k+margen)
    assert holgura > 0 and sum(Fraction(7, 5)**i / factorial(i) for i in range(6)) > 4
    print('margen al aumentar en 3/10^7, por 5·10^7', holgura)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('No usar -O')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--destino', type=Path)
    verificar(parser.parse_args().destino)
