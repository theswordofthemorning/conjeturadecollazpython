"""Coteja listas óptimas de historias sin tope de fecha mediante dos enumeraciones."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations

from cotejar_decodificacion import niveles


def por_fechas(r, cantidad, tope):
    modulo = 3**r
    numero_residuos = 2 * 3**(r-1)
    listas = defaultdict(list)
    for t in range(r, tope+1):
        for anteriores in combinations(range(1,t),r-1):
            fechas = anteriores+(t,)
            z = sum(3**i*pow(2**j,-1,modulo) for i,j in enumerate(fechas)) % modulo
            if len(listas[z]) < cantidad:
                palabra = tuple(j-i for i,j in zip((0,)+anteriores,fechas))
                listas[z].append((t,palabra))
        if len(listas) == numero_residuos and all(len(v)==cantidad for v in listas.values()):
            return dict(listas)
    raise ValueError('El tope de fecha no alcanzó para certificar la lista completa.')


def por_ramas(hasta, cantidad):
    tablas = [{0: [(0,())]}]
    for r in range(1,hasta+1):
        d = 2*3**(r-1)
        modulo = 3**r
        listas = defaultdict(list)
        # Más de cantidad periodos da cantidad alternativas mejores con el mismo sufijo.
        for g in range(1,cantidad*d+1):
            factor = pow(2**g,-1,modulo)
            for y, opciones in tablas[-1].items():
                z = (1+3*y)*factor % modulo
                listas[z].extend((t+g,(g,)+v) for t,v in opciones)
        tablas.append({z: sorted(opciones)[:cantidad] for z,opciones in listas.items()})
    return tablas


def cotejar(hasta, cantidad, tope, p):
    ramas = por_ramas(hasta,cantidad)
    _, minimos = niveles(hasta,p)
    for r in range(1,hasta+1):
        fechas = por_fechas(r,cantidad,tope)
        assert fechas == ramas[r]
        assert all(opciones[0]==minimos[r][z] for z,opciones in fechas.items())
        cuentas = Counter(t for opciones in fechas.values() for t,_ in opciones)
        exito = sum(n*p**r*(1-p)**(t-r) for t,n in cuentas.items())
        print(f'r={r}, M={cantidad}, p={p}: éxito = {exito}; última fecha necesaria {max(cuentas)}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--hasta', type=int, required=True)
    ap.add_argument('--cantidad', type=int, required=True)
    ap.add_argument('--tope', type=int, required=True)
    ap.add_argument('--sesgo', type=Fraction, required=True)
    args = ap.parse_args()
    if min(args.hasta,args.cantidad)<1 or args.tope<args.hasta or not 0<args.sesgo<1:
        ap.error('Use tamaño y profundidad positivos, tope suficiente y sesgo entre cero y uno.')
    cotejar(args.hasta,args.cantidad,args.tope,args.sesgo)
