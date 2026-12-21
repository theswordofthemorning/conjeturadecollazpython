"""Codex B. Saldo racional para los cinco padres de peso inicial 16."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import sys

J, W, Q = 389, 248, 3**14
S, K, U, B = 32768, 20480, 1024, 16384
C = F(K, S)
DELTA = F(2**16, 3**17)
BITS = 2**373
TRES = [3**i for i in range(412)]
PISO = [next(w for w, p in enumerate(TRES) if p > 2**j) for j in range(J+1)]


def largas(m, r):
    """Cuenta por propagación desde la primera impar de y, ya consumida."""
    # (peso efectivo, residuo de y en la fecha actual, aviso pendiente).
    v = {(r+1, 2, False): 1}
    assert r+1 >= PISO[m+1]
    for j in range(m+1, J):
        t = Counter()
        for (w, z, previo), n in v.items():
            assert w >= PISO[j]
            aviso = previo or 3**(w-1) < 2**j
            t[w+1, 2, z == 2 and aviso] += n
            if w >= PISO[j+1] and not (z == 1 and aviso):
                t[w, 3-z, aviso] += n
        v = t
    una = sum(n for (w, _, _), n in v.items() if w == W)
    varias = sum(n for (w, _, _), n in v.items() if w > W)
    return una, varias


def perfil():
    """Promedios de los mayorantes por prefijo. Todas las operaciones son exactas."""
    cuenta = Counter()
    general = Counter()
    especial = Counter()
    for linea in Path('CodexBPrefijos.txt').read_text().splitlines():
        j, w, n, suma = map(int, linea.split())
        assert 16 <= j <= J and PISO[j] <= w <= j
        assert 0 < n <= 2**(j-16) and 0 <= suma <= n*K
        resto = F(n*K-suma, S)
        R = F(2**j, TRES[w])
        L = max(0, F(2**J, TRES[W]) - R)
        assert L < C
        cuenta[j] += n
        general[j] += resto+n*R/3
        especial[j] += resto*(1-L/C)
    assert len(cuenta) == J-15 and cuenta[16] == 1
    return {j: tuple(F(t[j], 2**(j-16)) for t in (cuenta, especial, general))
            for j in cuenta}


def costo_largo():
    pref = perfil()
    total = F(0)
    with open('CodexBLargas.txt', 'w') as f:
        for r in range(11, W+1):
            m = TRES[r].bit_length()
            if m >= J or 3*TRES[r] < 2**(m+1):
                continue
            assert 18 <= m < J and 2**(m-1) < TRES[r] < 2**m
            lam = F(TRES[r], 2**m)
            una, varias = largas(m, r)
            def minimo(k):
                return min((pref[m-l][0]/2**l+lam*pref[m-l][k], l)
                           for l in range(min(15, m-16)+1))
            (a, l1), (b, l2) = minimo(1), minimo(2)
            importe = (a*una+b*varias)/2**(J-m)
            total += importe
            print(r, m, una, varias, l1, l2, ppb(importe, True), file=f)
    return total


def cargar():
    datos = Path('CodexBCdf.bin').read_bytes()
    assert len(datos) == 2*17*(B+2)*48
    def acc(w, z, e):
        if e < 0:
            return 0
        assert 10 <= w <= 26 and z in (0, 1, 2)
        i = ((17*(z == 1)+w-10)*(B+2)+min(B+1, e))*48
        return int.from_bytes(datos[i:i+48], sys.byteorder)
    for w in range(10, 27):
        for z in (1, 2):
            assert acc(w, z, B) <= acc(w, z, B+1) <= BITS
    return acc


def costo_corto(a, acc):
    """Para D distinto de cero, suma por estado tras la unión de sus columnas."""
    coste = 0
    activos = None
    vistos = set()
    for linea in Path(f'CodexBCol{a}.txt').read_text().splitlines():
        p, g, d, n = map(int, linea.split())
        assert p == a and (g, d) not in vistos
        vistos.add((g, d))
        if d == 0:
            assert g == 0 and activos is None and 0 < n <= Q
            activos = n
            continue
        assert 0 < n <= activos and -9 <= g <= 6
        u = F(d*65536, TRES[16+max(0, -g)])
        lo, hi = max(0, ceil(U*(u-DELTA))-150), floor(U*(u+C))
        assert d % TRES[max(g, 0)] == 0
        z = (-1-d//TRES[max(0, g)]) % 3
        assert z or g == 6
        if lo <= hi:
            c = acc(16-g, z, hi)-acc(16-g, z, min(B, lo-1))
            assert 0 <= c <= BITS
            coste += n*c
    return F(activos, Q), F(coste, Q*BITS)


def ppb(q, arriba=False):
    """Doce decimales por mil millones, redondeo hacia fuera."""
    x = (ceil if arriba else floor)(q*10**21)
    return f'{x//10**12}.{x%10**12:012d}'


def main():
    assert __debug__, 'Se requieren los controles assert'
    valores = Path('CodexBBase.txt').read_text().splitlines()
    assert valores[-1] == f'escala {S} {K}'
    neta = F(int(next(l.split()[1] for l in valores if l.startswith('neta '))), BITS)
    largo = costo_largo()
    print('base_min_ppb', ppb(neta))
    print('largas_max_ppb', ppb(largo, True))
    print('padre activas cortas_max_ppb libres_min_ppb')
    acc = cargar()
    with open('CodexBRacionales.txt', 'w') as f:
        print('base', neta, file=f)
        print('largas', largo, file=f)
        for a in (1, 4, 5, 7, 8):
            padre = 65536*a-1
            fraccion, corto = costo_corto(a, acc)
            saldo = fraccion*(neta-largo)-corto
            print(padre, fraccion*Q, ppb(corto, True), ppb(saldo))
            print(padre, fraccion, corto, saldo, file=f)
            assert saldo > F(1, 10**7)


if __name__ == '__main__':
    main()
