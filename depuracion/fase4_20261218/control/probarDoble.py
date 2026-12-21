"""Comprobar ambos visitantes en los bordes y en bloques largos."""
from argparse import ArgumentParser


def visita(x, p):
    r = x
    for _ in range(p):
        r = r//2 if not r % 2 else (3*r+1)//2
    return r


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    op = parser.parse_args()
    assert op.hasta >= 99
    n = 0
    for h in range(1, op.hasta+1):
        for t in (1, 2, 3, 4, 5, 17, 18, 2**500-1, 2**500):
            v = 3**(2*h-1)*t-2
            a = 8**h*t-2**(h+2)
            b = 8**h*t-5
            assert (a == 0) == (h == t == 1)
            assert 0 <= a < b
            assert 3*visita(a, 3*h)+1 == v
            assert visita(b, 3*h) == 3*v+1
            assert visita(a if v % 2 == 0 else b, 3*h+1) == visita(v, 1)
            w = 3**(3*h+1)*t-2
            c = 2**(3*h)*t-1
            d = 2**(3*h)*3**(h+2)*t-5
            assert 0 < c < d
            assert 3*visita(c, 3*h)+1 == w
            assert visita(d, 3*h) == 3*w+1
            assert visita(c if w % 2 == 0 else d, 3*h+1) == visita(w, 1)
            n += 2
    print(n, "pares de visitantes verificados")


if __name__ == "__main__":
    main()
