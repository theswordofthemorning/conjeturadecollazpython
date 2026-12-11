"""Contraste por residuos y órbitas físicas, con alumnos construidos desde ambas cuencas."""
import argparse
from itertools import product

from construir_visita_cuarto import etiqueta, paso
from salidas_del_ciclo import numeradores


def origen_ciclico(v, g):
    e = s = 0
    z = v
    while s < g:
        s += z%2
        z = -paso(-z)
        e += 1
    return z << e


def comprobar(k):
    b = 60*k+4
    t = 3*b
    palabras = []
    for bits in product((0,1),repeat=k):
        B = s = 0
        for j, h in enumerate(bits):
            if h:
                B = 3*B+(1<<j)
                s += 1
        palabras.append((s,B))
    unos, ciclos = numeradores(palabras)
    totales = [0,0,0]
    for u in range(1,2**k+1):
        m = (u << t)-5
        x = 9**b*u-5
        y, s = etiqueta(x,k)
        N = (3**s*9**b*u)-(y << k)
        ell, otro = ciclos[N]
        teorico = 0 if ell > s or (ell == s and otro) else (1 if N in unos else 2)
        encontrado = 2
        for v in (5,7,10,1):
            for g in range(-k if v == 1 else 0,k+1):
                if (v,g) == (5,0):
                    continue
                z = 2**(b+g) if v == 1 else origen_ciclico(v,g)
                assert 5 < z < m+5
                origen = m+5-z
                sitio, w = etiqueta(origen,t)
                assert w == 2*b-g
                final, extra = etiqueta(sitio,k)
                if final == y and w+extra == 2*b+s:
                    encontrado = min(encontrado, 1 if v == 1 else 0)
        assert encontrado == teorico
        totales[encontrado] += 1
    print(f"k={k} b={b} órbitas y numeradores: {totales}.")


def quinta_lejana(b):
    t = 3*b
    # Cuatro pares seguidos de un impar: x_t=16 módulo 32.
    u = 21*pow(9**b,-1,32)%32
    m = (u << t)-5
    z, s = etiqueta(m,t+5)
    for g in (0,1):
        origen = m+5-2**(b+g)
        assert etiqueta(origen,t+5) == (z,s)
        assert etiqueta(origen,t+4) != etiqueta(m,t+4)
    print(f"b={b} quinta impar y dos alumnos de distancias 2^b−5, 2^(b+1)−5.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    a = p.parse_args()
    if a.hasta < 1 or min(a.bloques) < 30:
        p.error("Se requiere horizonte positivo y al menos 30 bloques.")
    for k in range(1,a.hasta+1):
        comprobar(k)
    for b in a.bloques:
        quinta_lejana(b)
