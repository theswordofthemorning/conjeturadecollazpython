"""Citas con un socio proporcionalmente pequeño, por inversión de las ramas."""
from argparse import ArgumentParser
from fractions import Fraction


def clases(y, pendiente, reloj, mayoria):
    # En cada nodo t = a + modulo*i y el antepasado es u + v*i.
    p, q = (3, 4) if mayoria else (1, 1)
    pila = [(0, 1, 0, 1, y, pendiente)]
    while pila:
        d, potencia, a, modulo, u, v = pila.pop()
        if q*potencia >= p*y << d:
            # Todo ese cilindro cumple el precio y la desigualdad de tamaños.
            assert u > 0
            assert p*u*y <= q*(y + pendiente*a) and p*v*y <= q*pendiente*modulo
            assert not mayoria or (d > 0 and p*u*y < q*(y + pendiente*a))
            yield modulo, a
            continue
        if q*potencia*3**(reloj-d) < p*y << reloj:
            continue
        pila.append((d+1, potencia, a, modulo, 2*u, 2*v))
        if v % 3:
            i = (2-u)*v % 3
            pila.append((d+1, 3*potencia, a+modulo*i, 3*modulo,
                         (2*(u+v*i)-1)//3, 2*v))
        elif u % 3 == 2:
            pila.append((d+1, 3*potencia, a, modulo, (2*u-1)//3, 2*v//3))


def contar(m, b, h, reloj, mayoria):
    vistos = set()
    y, pendiente = m, 3**b << h
    for i in range(h+1):
        if y >= 2 or not mayoria:
            vistos.update(clases(y, pendiente, reloj, mayoria))
        if y & 1:
            y, pendiente = 3*y+1, pendiente*3
        y //= 2
        pendiente //= 2
    union = set()
    for modulo, a in sorted(vistos):
        p = modulo//3
        while p and (p, a % p) not in union:
            p //= 3
        if not p:
            union.add((modulo, a))
    return sum((Fraction(1, p) for p, _ in union), Fraction())


def informe():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--origenes", type=int, nargs="+", required=True)
    p.add_argument("--exponentes", type=int, nargs="+", required=True)
    p.add_argument("--fechas", type=int, nargs="+", required=True)
    p.add_argument("--reloj", type=int, required=True)
    p.add_argument("--mayoria", action="store_true")
    op = p.parse_args()
    assert not op.mayoria or min(op.origenes) > 1
    assert min(op.origenes) >= 1 and min(op.exponentes) >= 1
    assert min(op.fechas) >= 0 and op.reloj >= 0
    print("m,B,H,D_max,p_num,p_den")
    for m in op.origenes:
        for b in op.exponentes:
            for h in op.fechas:
                f = contar(m, b, h, op.reloj, op.mayoria)
                print(m, b, h, op.reloj, f.numerator, f.denominator, sep=",")


if __name__ == "__main__":
    informe()
