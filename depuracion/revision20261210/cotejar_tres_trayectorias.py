"""Contrasta la identidad ternaria por particiones físicas y por cadenas de dos puntos."""
import argparse
from collections import Counter
from itertools import product

from construir_visita_cuarto import etiqueta
from cotejar_cola_cigarras import por_estados
from cotejar_posicion_intervalo import tramo_central


def particiones(n, signo):
    cuentas = Counter()
    for v in range(2, 2**n+2):
        iniciales = (v, 9*v+signo, 81*v+10*signo)
        valores = []
        for i, x in enumerate(iniciales):
            y, peso = etiqueta(x, n)
            valores.append((y, peso+2*i))
        u, v, w = valores
        cuentas[u != v, v != w, u != w] += 1
    total = 2**n
    primera = total - por_estados(2, signo, n)[0]
    extremos = total - por_estados(4, 10*signo, n)[0]
    assert sum(m for (a,b,c),m in cuentas.items() if a) == primera
    assert sum(m for (a,b,c),m in cuentas.items() if b) == primera
    assert sum(m for (a,b,c),m in cuentas.items() if c) == extremos
    distintas = cuentas[True, True, True]
    solo_centro = sum(m for (a,b,c),m in cuentas.items() if a and b)
    assert 2*solo_centro == 2*primera - extremos + distintas
    if n <= 8:
        h = n+3
        # Elegir una clase impar con el signo solicitado y una fase de los pares.
        for u0 in (1, 3, 5, 7):
            e = 0 if 3**h*u0 % 4 == 1 else -1
            z = (3**(h-e)*u0-1)//4
            if (-1 if z % 2 else 1) == signo:
                dos = sum(tramo_central(h, u)[0] == 2 for u in range(u0, 2**h, 8))
                assert dos == solo_centro
    print(f"D={signo:+d}, n={n}: tres clases {distintas}/{total}, "
          f"centro separado de ambos {solo_centro}/{total}; dos comparaciones de vecinos {primera}/{total} cada una.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizontes", type=int, nargs="+", required=True)
    args = p.parse_args()
    if min(args.horizontes) < 0:
        p.error("Los horizontes son no negativos.")
    assert all((b-a)*(c-b) <= 0 for a,b,c in product((0,1), repeat=3))
    for n in args.horizontes:
        for signo in (-1, 1):
            particiones(n, signo)
