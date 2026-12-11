"""Contrasta la cuenta de fronteras aisladas y la proporción que comparte etiqueta."""
import argparse
from pathlib import Path
import sys

from construir_visita_cuarto import etiqueta
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from verificar_longitudes import cargas_hasta
from verificar_ventanas import contadores_directos


def medir(inicio, fin, radios):
    h = (inicio.bit_length()-1)//2
    extremos = range(inicio-max(radios),fin+max(radios)+1)
    estados = {n:etiqueta(n,h) for n in extremos}
    cargas = cargas_hasta(extremos.stop)
    for n in extremos:
        e,o = contadores_directos(n)
        assert cargas[n] == e-2*o
    for r in radios:
        total = 0
        desacuerdo = 0
        aislados = 0
        cambios = 0
        for n in range(inicio,fin):
            total += 2*r+1
            desacuerdo += sum(estados[j] != estados[n] for j in range(n-r,n+r+1))
            if cargas[n] != cargas[n+1]:
                cambios += 1
                if all(cargas[j] == cargas[n] for j in range(n-r+1,n+1)) and all(
                        cargas[j] == cargas[n+1] for j in range(n+1,n+r+1)):
                    aislados += 1
        pares_distintos = sum(cargas[m] != cargas[m+r] for m in range(inicio-r+1,fin))
        assert r*aislados <= pares_distintos
        print(f"r={r}, desacuerdos a plazo {h}: {desacuerdo}/{total}; "
              f"cambios con ambas piezas ≥r: {aislados}/{cambios}; "
              f"testigos distintos a distancia r: {pares_distintos}.")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inicio',type=int,required=True)
    p.add_argument('--fin',type=int,required=True)
    p.add_argument('--radios',type=int,nargs='+',required=True)
    args = p.parse_args()
    if min(args.radios) < 1 or args.inicio <= max(args.radios)+1 or args.fin <= args.inicio:
        p.error('Se requiere una ventana positiva con margen para los radios.')
    medir(args.inicio,args.fin,args.radios)
