"""Visitas físicas a a+1, a−2, a−6, a−20. Reloj T, sin parar en 1."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def iterar(x, j):
    for _ in range(j):
        if x%2:
            x = 3*x+1
        x //= 2
    return x


def lado(x):
    s = ((x+1) & -(x+1)).bit_length()-1
    return (pow(3, s, 4)*((x+1) >> s))%4 == 1, s+2


def visitantes(k, u):
    p = 8**(k-1)*u
    return [(4**k*u-1, 2*k+2, 1), (4*p-7, 3*k+1, -2),
            (2*p-7, 3*k, -6), (p-10, 3*k-1, -20)]


def verificar(r, k, casos):
    periodo = 8**(k+2)
    t0 = ((periodo//4-9*iterar(r, 16)-50)*pow(3**15, -1, periodo))%periodo
    cuenta = Counter()
    for i in range(casos):
        n = r+589824*(t0+i*periodo)
        j = 22+3*k
        a = iterar(n, j-3)//8
        u = (4*a+5)//9**k
        assert u%4 == 1 and 9**k*u == 4*a+5
        assert iterar(n, j) == 3*a+2 and iterar(n-1, j) == 9*a+8
        visitas = visitantes(k, u)
        for m, h, delta in visitas:
            assert 0 < m < n and iterar(m, h) == a+delta
        izq = a%4 == 2
        if izq:
            v = a//4
            marca, duracion = lado(v)
            m, h, delta = visitas[0 if marca else 1]
            assert iterar(n, j+2) == 3*v+2 == iterar(a, 2)
            reloj = j+2+duracion
            assert iterar(n, reloj) == iterar(m, h+2+duracion)
            cuenta["a+1" if marca else "a−2"] += 1
        else:
            cuenta["otro"] += 1
    return cuenta


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--vueltas", required=True, type=int, nargs="+")
    p.add_argument("--casos", required=True, type=int)
    args = p.parse_args()
    if min(args.vueltas) < 9 or args.casos <= 0:
        p.error("Se contrasta k≥9 con muestra positiva")
    grupo = [int(t.split()[0]) for t in args.padres.read_text().splitlines()
             if int(t.split()[0])%65536 == 15775]
    assert len(grupo) == 5
    total = Counter()
    for r in grupo:
        fila = sum((verificar(r, k, args.casos) for k in args.vueltas), Counter())
        print(r, sorted(fila.items()))
        total.update(fila)
    print("pares", total.total(), "visitas", 4*total.total(), sorted(total.items()))
