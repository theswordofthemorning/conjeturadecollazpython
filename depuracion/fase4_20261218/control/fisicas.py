"""Verificación con los enteros del intervalo de Mayoria, sin test de pendiente."""
from argparse import ArgumentParser
from fractions import Fraction


def paso(x):
    u, b = divmod(x, 2)
    return 3*u+2 if b else u


def sirve(m, n, h, d):
    y, z = m, n
    for _ in range(h+1):
        if y == 2:
            assert z % 3 == 2
        if y >= 2:
            nivel = [z]
            for _ in range(d):
                anterior = [2*x for x in nivel]
                anterior.extend((2*x-1)//3 for x in nivel if x % 3 == 2)
                if any(0 < x < n and 3*x*y < 4*z for x in anterior):
                    return True
                nivel = anterior
        y, z = paso(y), paso(z)
    return False


def informe():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--origenes", type=int, nargs="+", required=True)
    p.add_argument("--exponentes", type=int, nargs="+", required=True)
    p.add_argument("--fechas", type=int, nargs="+", required=True)
    p.add_argument("--reloj", type=int, required=True)
    op = p.parse_args()
    assert min(op.origenes) >= 2 and min(op.exponentes) >= 1
    assert min(op.fechas) >= 0 and op.reloj >= 1
    print("m,B,H,D_max,p_num,p_den")
    for m in op.origenes:
        for b in op.exponentes:
            for h in op.fechas:
                a = 3**(h+op.reloj+1)*(m+1)
                total = 3**op.reloj
                cantidad = sum(sirve(m, m+2**h*3**b*(a+t), h, op.reloj)
                               for t in range(total))
                y = m
                pasa = False
                for _ in range(h+1):
                    pasa |= y == 2
                    y = paso(y)
                assert cantidad == total if pasa else 9*cantidad <= 4*total
                f = Fraction(cantidad, total)
                print(m, b, h, op.reloj, f.numerator, f.denominator, sep=",")


if __name__ == "__main__":
    informe()
