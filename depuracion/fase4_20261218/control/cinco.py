"""Segunda imitación y salida a tres cimas en las cinco progresiones."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def avanzar(n, reloj):
    for _ in range(reloj):
        n = n//2 if n%2 == 0 else (3*n+1)//2
    return n


def familias(padres, vueltas, cantidad):
    lista = [int(f.split()[0]) for f in padres.read_text().splitlines()]
    grupo = sorted(r for r in lista if r%65536 == 15775)
    assert len(grupo) == 5
    for r in grupo:
        x = avanzar(r, 16)
        clases, maximos = [], [0, 0]
        total = Counter()
        for k in range(vueltas+1):
            periodo = 8**(k+2)
            t0 = ((2*8**(k+1)-50-9*x)*pow(3**15, -1, periodo))%periodo
            if k < 4:
                clases.append(t0)
            for i in range(cantidad):
                n = r+589824*(t0+periodo*i)
                h = 22+3*k
                p, q = avanzar(n, h-3), avanzar(n-1, h-3)
                assert p%8 == 5 and q == 3*p+5
                a = p//8
                b, c = avanzar(p, 3), avanzar(q, 3)
                assert b == 3*a+2 and c == 9*a+8
                assert (a < n) == (k <= 8) and a != n
                assert (8*a+10)*8**(k+1)*65536 == 9**k*(3**13*n+5286131)
                s = ((a+1) & -(a+1)).bit_length()-1
                lado = (pow(3, s, 4)*((a+1) >> s))%4 == 1
                l, m, d = (avanzar(y, s+2) for y in (a, b, c))
                assert (m == d) == lado and (m == l) != lado
                total[k <= 8, "derecha" if lado else "izquierda"] += 1
                maximos[lado] = max(s, maximos[lado])
        print("padre", r, "t inicial k de 0 a 3", *clases)
        print("pares", sum(total.values()), "s máximos", *maximos)
        print("k<=8 y lado", sorted(total.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--vueltas", type=int, required=True)
    p.add_argument("--cantidad", type=int, required=True)
    op = p.parse_args()
    if op.vueltas < 0 or op.cantidad < 1:
        p.error("Revisar los tamaños")
    familias(op.padres, op.vueltas, op.cantidad)
