"""Simplificación de progresiones de Collatz emparejadas con el mismo índice.

--recta x A representa x+A*n. --rango calcula la posición de cada recta
en el árbol de su forma reducida. El coste de esa segunda parte puede
crecer rápidamente con el presupuesto de impares y la pendiente.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache


def factores(a):
    w = 0
    while a % 3 == 0:
        a //= 3
        w += 1
    return a, w


def prefijo(x, a):
    if x <= 0 or a <= 0:
        raise ValueError("Se requieren inicio y paso positivos")
    salida = [(x, a)]
    while a % 2 == 0:
        if x % 2:
            x, a = 3*x+1, 3*a
            salida.append((x, a))
        x, a = x//2, a//2
        salida.append((x, a))
    return salida


def ultima(x, a):
    d = (a & -a).bit_length()-1
    z = x
    w = 0
    for _ in range(d):
        if z % 2:
            w += 1
            z = 3*z+1
        z //= 2
    c = (a >> d)*3**w
    l = 1 if z % 3 == 2 else 2
    if z % 3 and c % 3 == 0 and l <= d:
        return d+w-l, (z << l, c << l)
    return None


@dataclass(frozen=True, order=True)
class Ruta:
    paso: int
    inicio: int
    d: int
    p: int


def rutas(z, c, techo, limite=None):
    """Todos los nodos con paso no superior al techo. No se limita d."""
    k, w = factores(c)
    pila = [(z, 0, 0, c)]
    visitados = 0
    while pila:
        y, d, p, a = pila.pop()
        if k << (d+w-p) > techo:
            continue
        visitados += 1
        if limite is not None and visitados > limite:
            raise ValueError("Límite de nodos alcanzado. No se certificó el rango")
        if a <= techo:
            yield Ruta(a, y, d, p)
        if p == w or y % 3 == 0:
            # Sólo quedan divisiones por dos. El paso se duplica hacia atrás.
            if 2*a <= techo:
                pila.append((2*y, d+1, p, 2*a))
            continue
        pila.append((2*y, d+1, p, 2*a))
        if y % 3 == 2:
            pila.append(((2*y-1)//3, d+1, p+1, (a//3)*2))


@lru_cache(maxsize=128)
def vale(w):
    for j in range(1, w+1):
        a = 3**j
        b = 1 << a.bit_length()
        if b > (b-a) << max(2, j):
            raise ArithmeticError("Falló la cota de separación relativa")
    return True


def texto(r):
    return str(r[0])+" + "+str(r[1])+" n"


def resumen(rectas, rango, limite):
    grupos = defaultdict(list)
    for x, a in rectas:
        camino = prefijo(x, a)
        grupos[camino[-1]].append(camino)
    for (z, c), caminos in grupos.items():
        print("Forma reducida", texto((z, c)))
        comunes = set(caminos[0])
        for camino in caminos[1:]:
            comunes.intersection_update(camino)
        primer = next(f for f in caminos[0] if f in comunes)
        print("Primer punto afín común en los prefijos", texto(primer))
        uv = [f for f in caminos[0] if f in comunes and f[0] % 6 == 4 and f[1] % 6 == 0]
        if uv:
            print("Última V afín común", texto(uv[-1]))
        else:
            print("Sin V afín común en los prefijos")
        tabla = {}
        if rango:
            k, w = factores(c)
            vale(w)
            orden = sorted(rutas(z, c, max(p[0][1] for p in caminos), limite))
            tabla = {(u.inicio, u.paso): i for i, u in enumerate(orden)}
            assert len(tabla) == len(orden)
            print("Factor residual", k, "presupuesto de impares", w)
            print("Mínimo para n positivo", texto((orden[0].inicio, orden[0].paso)))
        for camino in caminos:
            x, a = camino[0]
            dato = [texto((x, a)), "C al primer punto", camino.index(primer)]
            if uv:
                dato.extend(["C a la última V", camino.index(uv[-1])])
            if rango:
                dato.extend(["socios menores para n positivo", tabla[x, a]])
            print(*dato)
    if len(grupos) > 1:
        print("Entre grupos no hay plazo uniforme de encuentro")


def directa(z, c, n, x):
    """Control por enteros individuales. Cuenta visitantes, no fechas."""
    _, w = factores(c)
    objetivo = z+c*n
    socios = set()
    for y in range(1, x):
        u, p = y, 0
        while p <= w:
            if u == objetivo:
                socios.add(y)
                break
            if u % 2:
                p += 1
                u = 3*u+1
            u //= 2
    return socios


def comprueba():
    cuenta = 0
    for x in range(1, 201):
        for a in range(1, 257):
            camino = prefijo(x, a)
            marcas = [(i, f) for i, f in enumerate(camino) if f[0] % 6 == 4 and f[1] % 6 == 0]
            assert (marcas[-1] if marcas else None) == ultima(x, a)
            cuenta += 1
    print("Últimas V contrastadas", cuenta)
    casos = 0
    for z in range(1, 51):
        for k in (1, 5):
            for w in range(7):
                c = k*3**w
                orden = sorted(rutas(z, c, c))
                vale(w)
                assert orden[-1] == Ruta(c, z, 0, 0)
                for n in (1, 2):
                    valores = [u.inicio+u.paso*n for u in orden]
                    assert valores == sorted(set(valores))
                    assert set(valores[:-1]) == directa(z, c, n, z+c*n)
                    casos += 1
    print("Listas de socios contrastadas por barrido", casos)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--recta", type=int, nargs=2, action="append", metavar=("x", "A"))
    p.add_argument("--rango", action="store_true")
    p.add_argument("--max-nodos", type=int)
    p.add_argument("--comprobar", action="store_true")
    args = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    try:
        if args.comprobar:
            comprueba()
        if args.recta:
            resumen(args.recta, args.rango, args.max_nodos)
        elif not args.comprobar:
            for rectas in ([(4, 8), (5, 8)], [(196, 512), (197, 512), (204, 512),
                                               (205, 512), (7, 18)], [(1, 1), (1, 3)]):
                resumen(rectas, True, args.max_nodos)
    except ValueError as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
