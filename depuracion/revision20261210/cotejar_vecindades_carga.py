"""Compara las dos etiquetas vecinas en la ventana de carga mediante dos mapas."""
import argparse
from collections import Counter
from pathlib import Path
import sys

from construir_visita_cuarto import etiqueta

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from verificar_longitudes import cargas_hasta
from verificar_ventanas import contadores_directos


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--inicio", type=int, required=True)
    p.add_argument("--fin", type=int, required=True)
    p.add_argument("--carga", type=int, required=True)
    p.add_argument("--radios", type=int, nargs="+", required=True)
    args = p.parse_args()
    rmax = max(args.radios)
    if min(args.radios) < 1 or args.inicio <= rmax+1 or args.fin <= args.inicio:
        p.error("Se requieren radios positivos y una ventana positiva con margen izquierdo.")
    a = args.inicio-rmax
    z = args.fin+rmax+1
    cargas = cargas_hasta(z)
    h = (args.inicio.bit_length()-1)//2
    estados = {}
    for n in range(a,z):
        e, o = contadores_directos(n)
        assert cargas[n] == e-2*o
        x, s = etiqueta(n,h)
        assert n > 2**h
        par = (x,s)
        if par in estados:
            assert estados[par] == cargas[n]
        estados[par] = cargas[n]
    for r in args.radios:
        cambios = Counter()
        centros = Counter()
        for n in range(args.inicio,args.fin):
            if cargas[n] != cargas[n+1]:
                etiquetas = set(cargas[n-r:n+r+2])
                cambios[len(etiquetas)] += 1
            if cargas[n] == args.carga:
                etiquetas = set(cargas[n-r:n+r+1])
                centros[len(etiquetas)] += 1
        print(f"R={r}; cambios con sólo dos etiquetas {cambios[2]}/{sum(cambios.values())}; "
              f"semillas de carga {args.carga} con hasta dos etiquetas {centros[1]+centros[2]}/{sum(centros.values())}.")
    print(f"Etiquetas contrastadas por dos mapas en [{a},{z}), {len(estados)} estados distintos "
          f"al paso {h} con igualdad de etiqueta para cada fusión.")
