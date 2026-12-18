"""Densidad sobre índices derechos elegidos. Una celda representa p=a+m*n."""
import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path

from control_regreso_total import exigir


def exponente(x):
    return (x & -x).bit_length()-1


def signo(x):
    r = exponente(x)
    return (-1)**(r+((x >> r) % 4)//2)


def fijo(a, b):
    # El factor asociado a la parte impar sólo exige dos cifras.
    if a and exponente(a)+2 <= exponente(b):
        return signo(a)
    return 0


def proporcion(p, colores):
    a, m = p
    faltan = {}
    for raiz, valor in colores.items():
        d, n = raiz.denominator, raiz.numerator
        color = fijo(a*d-n, m*d)*signo(d)
        if not color:
            faltan[raiz] = valor
        elif color != valor:
            return Fraction()
    if len(faltan) <= 1:
        return Fraction(1, 1+len(faltan))
    return (proporcion((a, 2*m), faltan)+proporcion((a+m, 2*m), faltan))/2


class Partir(Exception):
    """Hace falta otra cifra de p o el signo de p menos una raíz racional."""


def resto(x, m):
    a, b = x
    if b % m:
        raise Partir(2 if m % 2 == 0 else 3)
    return a % m


def coincide(x, r, m):
    a, b = x
    d = 3
    while (a-r) % d == 0 and d < m:
        d *= 3
    return resto(x, d) == r % d


def vertical(p, colores, x):
    a, b = x
    c = fijo(a+1, b)
    if c:
        return c == 1
    u, m = p
    raiz = u-Fraction((a+1)*m, b)
    if raiz not in colores:
        raise Partir(raiz)
    return colores[raiz]*signo(b)*signo(m) == 1


def anterior(x, y):
    return (x[1], x[0]) < (y[1], y[0])


def pequeno(p, t):
    a, b = t
    d = 3 if resto(t, 3) == 0 else 6
    l = a//d, b//d
    if anterior(l, p) or l == p:
        return True
    if not coincide(l, 2, 9):
        return False
    return anterior((l[0]//9, l[1]//9), p)


def hojas(p, colores, H):
    u, m = p
    x = 81*u+20, 81*m
    por_ver = [x]
    for _ in range(H):
        a, b = x
        x = ((3*a+1)//2, 3*b//2) if resto(x, 2) else (a//2, b//2)
        por_ver.append(x)
    vistos = set()
    resultado = set()
    while por_ver:
        x = por_ver.pop()
        if x in vistos:
            continue
        vistos.add(x)
        a, b = x
        if b <= 3*m:
            if b < 3*m or a <= 3*u:
                return None
        hijos = []
        if resto(x, 3) == 2:
            hijos.append(((2*a-1)//3, 2*b//3))
        if resto(x, 4) == 1:
            hijos.append(((3*a+1)//4, 3*b//4))
        if a % 2 == 0 or vertical(p, colores, x):
            hijos.append((a//2, b//2))
        if hijos:
            por_ver.extend(hijos)
        else:
            if pequeno(p, x):
                return None
            resultado.add(x)
    return resultado


def elegido_menor(p, x):
    a, b = x
    for m, e in ((9, 2), (81, 20)):
        if b > m*p[1] or not coincide(x, e, m):
            continue
        k = (a-e)//m, b//m
        if m == 9:
            if (anterior(k, p) or k == p) and resto(k, 8) in (1, 5, 7) and not coincide(k, 2, 9):
                return True
        elif anterior(k, p) and resto(k, 8) in (3, 5, 7):
            return True
    return False


def visita(p, colores, H, terminales):
    pendientes = list(terminales)
    vistos = set()
    while pendientes:
        x = pendientes.pop()
        a, b = x
        if x in vistos or b*2**H > 81*p[1]*3**H:
            continue
        vistos.add(x)
        estados = {x}
        for i in range(H+1):
            padres = set()
            for y in sorted(estados):
                c, d = y
                if d*2**(H-i) > 81*p[1]*3**(H-i) or not resto(y, 3):
                    continue
                if elegido_menor(p, y):
                    return True
                if i < H:
                    padres.add((2*c, 2*d))
                    if c % 3 == 2:
                        padres.add(((2*c-1)//3, 2*d//3))
            estados = padres
        if resto(x, 2):
            pendientes.append(((3*a+1)//2, 3*b//2))
        if resto(x, 3) == 1:
            pendientes.append(((4*a-1)//3, 4*b//3))
        pendientes.append((2*a, 2*b))
        if not vertical(p, colores, x):
            pendientes.append((2*a+1, 2*b))
    return False


def medir(H, lector, archivo=None):
    por_ver = [((u, 8), {}) for u in (3, 5, 7)]
    total = Counter()
    cortes = Counter()
    while por_ver:
        p, colores = por_ver.pop()
        a, m = p
        peso = proporcion(p, colores)
        if not peso:
            continue
        try:
            ts = hojas(p, colores, H)
            caso = 'codigo' if ts is None else (
                'lector' if lector and visita(p, colores, H, ts) else 'resto')
        except Partir as e:
            q, = e.args
            if isinstance(q, Fraction):
                cortes['color'] += 1
                for valor in (-1, 1):
                    por_ver.append((p, {**colores, q: valor}))
            else:
                cortes[q] += 1
                for i in range(q):
                    por_ver.append(((a+i*m, q*m), colores))
            continue
        if archivo is not None:
            fila = [H, a, m, caso, str(peso)]
            for raiz, valor in sorted(colores.items()):
                fila.extend((raiz.numerator, raiz.denominator, valor))
            print(*fila, file=archivo)
        cortes['fin'] += 1
        total[caso] += 8*peso/(3*m)
    exigir(sum(total.values()) == 1, total)
    print(H, total['codigo'], total['lector'] if lector else '-',
          total['resto'], cortes['fin'], cortes[2], cortes[3], cortes['color'], flush=True)
    return total


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plazos', nargs='+', type=int, required=True)
    parser.add_argument('--lector', action='store_true')
    parser.add_argument('--celdas', type=Path)
    args = parser.parse_args()
    print('H codigo lector_adicional resto celdas binarias ternarias signos')
    for plazo in args.plazos:
        exigir(plazo >= 0, plazo)
        if args.celdas:
            args.celdas.mkdir(parents=True, exist_ok=True)
            with (args.celdas/f"celdas{plazo}").open("w") as archivo:
                medir(plazo, args.lector, archivo)
        else:
            medir(plazo, args.lector)
