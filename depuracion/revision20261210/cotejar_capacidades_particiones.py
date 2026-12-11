"""Encierra las siete capacidades de bipartición con prefijos y aritmética entera."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

# Orden C,A,B,E. Se representan sitios como 3**peso*x + aditivo.
INICIO = ((1, -5), (1, -7), (1, -10), (0, -5))
NOMBRES = ("C", "A", "B", "E")
PARES = tuple(combinations(range(4), 2))
ESCALA = 3 * 2**20
CAJAS = {
    (0, 1): (5644688, 16895910),
    (1, 1): (3170953, 11580584),
    (2, 1): (6285491, 22991141),
    (2, -1): (6399084, 23329473),
}


def atajo(x):
    return (3*x+1)//2 if x % 2 else x//2


def prolongar(familia, bit):
    hijos = []
    for peso, aditivo in familia:
        y = 3**peso*bit + aditivo
        hijos.append((peso+y%2, atajo(y)))
    minimo, origen = min(hijos)
    return tuple((peso-minimo, y-3**(peso-minimo)*origen) for peso, y in hijos)


def canonico(i, j):
    (p, x), (q, y) = sorted((i, j))
    return q-p, y-3**(q-p)*x


def cotas_par(g, d):
    """Cotas de g+f(g,d) en unidades 1/ESCALA, incluida la absorción."""
    if (g, d) == (0, 0):
        return 0, 0
    potencia = 3**g
    # Techo de la raíz de 4+|d|/3**g.
    techo = 1 + isqrt((4*potencia+abs(d)-1)//potencia)
    base = ESCALA * g
    bajo = ESCALA * 3
    if g == 0:
        bajo += 4*ESCALA//3
    elif g == 1 and d % 2 and d != 1:
        bajo += 2*ESCALA//3
    alto = ESCALA*28 + (min(17*g,167)+techo)*(ESCALA//64)
    if (g,d) in CAJAS:
        inf, sup = CAJAS[g,d]
        bajo, alto = max(bajo,3*inf), min(alto,3*sup)
    assert 0 < bajo <= alto
    return base+bajo, base+alto


def intervalos(distribucion):
    bajos, altos, crudos = [Counter() for _ in range(3)]
    for familia, cantidad in distribucion.items():
        if len(set(familia)) == 1:
            continue
        intervalos_par = {ij: cotas_par(*canonico(familia[ij[0]],familia[ij[1]])) for ij in PARES}
        for mascara in range(1, 8):
            bloque = tuple(i > 0 and bool(mascara & (1 << (i-1))) for i in range(4))
            cruzados = [ij for ij in PARES if bloque[ij[0]] != bloque[ij[1]]]
            # Si una clase existente cruza el corte, el corte ya es imposible.
            alto = min(intervalos_par[ij][1] for ij in cruzados)
            altos[mascara] += cantidad * alto
            if alto and len(set(familia)) == 2:
                i,j = cruzados[0]
                bajo = intervalos_par[i,j][0]
                bajos[mascara] += cantidad * bajo
                crudos[mascara] += cantidad * abs(familia[i][0]-familia[j][0]) * ESCALA
    return bajos, altos, crudos


def fisico(v, h):
    salida = []
    for peso, aditivo in INICIO:
        y = 3**peso*v + aditivo
        for _ in range(h):
            peso += y%2
            y = atajo(y)
        salida.append((peso,y))
    minimo, origen = min(salida)
    return tuple((peso-minimo, y-3**(peso-minimo)*origen) for peso,y in salida)


def cotejar_fisico(distribucion, h):
    fisicos = Counter(fisico(v,h) for v in range(2**h,2**(h+1)))
    assert fisicos == distribucion


def despejar(masas):
    dist = {}
    for i,j in PARES:
        def lado(k, mascara):
            return k > 0 and bool(mascara & (1 << (k-1)))
        dist[i,j] = sum(valor for m,valor in masas.items() if lado(i,m) != lado(j,m))
    dobles = {(i,j):(dist[0,i]+dist[0,j]-dist[i,j])/2 for i,j in PARES if i}
    z = masas[7]
    for i in range(1,4):
        assert masas[1 << (i-1)] == dist[0,i]-sum(v for ij,v in dobles.items() if i in ij)+z
    for (i,j), valor in dobles.items():
        assert masas[(1 << (i-1)) | (1 << (j-1))] == valor-z


def ejecutar(plazos, fisico_hasta):
    distribucion = Counter({INICIO:1})
    anteriores = [Fraction(0)]*8
    for h in range(max(plazos)+1):
        assert sum(distribucion.values()) == 2**h
        if h in plazos:
            if h <= fisico_hasta:
                # En h=0 la forma inicial aún no se ha centrado.
                if h == 0:
                    assert len(distribucion) == 1 and fisico(0,0) == tuple((p,d+5*3**p) for p,d in INICIO)
                else:
                    cotejar_fisico(distribucion,h)
            bajos, altos, crudos = intervalos(distribucion)
            denominador = ESCALA*2**h
            masas = {m:Fraction(crudos[m],denominador) for m in range(1,8)}
            despejar(masas)
            print(f"h={h}, {len(distribucion)} familias canónicas; cotas en milésimas hacia fuera.")
            for m in range(1,8):
                assert anteriores[m] <= masas[m] <= Fraction(bajos[m],denominador)
                anteriores[m] = masas[m]
                assert bajos[m] <= altos[m]
                etiqueta = "".join(NOMBRES[k] for k in range(1,4) if m & (1 << (k-1)))
                print(f"  {etiqueta:3s} [{1000*bajos[m]//denominador}, {-(-1000*altos[m]//denominador)}]")
            brecha = 2*(bajos[1]+bajos[5])
            print(f"  f(0,2)+f(0,3)-f(0,5) ≥ {1000*brecha//denominador}/1000.")
        if h < max(plazos):
            siguiente = Counter()
            for familia, cantidad in distribucion.items():
                for bit in (0,1):
                    siguiente[prolongar(familia,bit)] += cantidad
            distribucion = siguiente


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plazos", nargs="+", type=int, required=True)
    p.add_argument("--fisico-hasta", type=int, required=True)
    args = p.parse_args()
    if min(args.plazos) < 0 or args.fisico_hasta < 0:
        p.error("Se requieren plazos no negativos.")
    ejecutar(set(args.plazos),args.fisico_hasta)
