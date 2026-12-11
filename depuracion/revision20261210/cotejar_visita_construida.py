"""Verifica los bordes y los ejemplos exclusivos por el mapa clásico positivo."""
import argparse
import csv
from pathlib import Path
import sys

from construir_visita_cuarto import construir

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from cotejar_tres_familias import pasa


def trayectoria(n, pasos):
    peso = 0
    yield n, peso
    for _ in range(pasos):
        if n % 2:
            n = 3*n+1
            peso += 1
        n //= 2
        yield n, peso


def bordes(desde, hasta):
    with Path(__file__).with_name("prefijos_cortos.csv").open() as archivo:
        prefijos = {(int(f["t"]), int(f["sector"])): tuple(int(f[c]) for c in
                    ("bits_previos", "resto_previo", "bits_de_y", "resto_de_y"))
                    for f in csv.DictReader(archivo)}
    for sector in (3, 7):
        prescritos = 0
        for t in range(desde, hasta+1):
            h, resto, largo, referencia = prefijos.get((t, sector), (0, 0, 0, 0))
            if largo:
                u = next(u for u in (1, 3, 5, 7) if 3**(t-2)*u % 8 == sector)
                inicio = 2**t*(u+8*resto)-1
                y, s = list(trayectoria(inicio, t+3+h))[-1]
                resto += (((referencia-y)*pow(3**s, -1, 2**largo)) % 2**largo) << h
            prescritos += (h+largo > 0)
            m, j, q, _, _, margen = construir(t, sector, h+largo, resto)
            cumple = True
            for i, ((x, s), (y, v)) in enumerate(zip(trayectoria(m-4, j), trayectoria(m, j))):
                cumple &= 3**v >= 2**i
            assert cumple and margen and (x, s) == (y, v) and v == q
            assert j-(t+3) <= 21*t
        print(f"Sector {sector} entre {desde} y {hasta}. Visita y plazo verificados "
              f"en {hasta-desde+1} longitudes, con {prescritos} prefijos adicionales.")


def exclusivo_512(sector, bits, resto):
    m, j, q, _, _, margen = construir(512, sector, bits, resto)
    assert margen
    sitio, _ = list(trayectoria(m, j))[-1]
    pares = (3**q).bit_length()-j
    m += ((-sitio*pow(3**q, -1, 2**pares)) % 2**pares) << j
    descenso = j+pares
    periodo = 2**descenso
    # Fijar además el resto ternario cero para superar el inventario directo.
    m += periodo*((-m*pow(periodo, -1, 3**9)) % 3**9)
    assert m % 3**9 == 0 and pasa(m, 0, 32)
    for candidato in (m % periodo, m, m+periodo):
        camino = list(trayectoria(candidato, descenso))
        assert all(y >= candidato and 3**s >= 2**i for i, (y, s) in enumerate(camino[:-1]))
        assert camino[-1][0] < candidato and 3**camino[-1][1] < periodo
        for d in (1, 2, 3):
            alumno = list(trayectoria(candidato-d, descenso-1))
            assert alumno[-1][1] != camino[-2][1]
    # Controles individuales con cualquier reloj. El límite sólo detecta
    # un error en la reproducción: se exige una visita o una repetición real.
    sitios = {y: i for i, (y, _) in enumerate(trayectoria(m, descenso-1))}
    fechas = []
    for d in (1, 2, 3, 4):
        vistos = set()
        for i, (y, _) in enumerate(trayectoria(m-d, 10000)):
            if y in sitios or y in vistos:
                break
            vistos.add(y)
        assert (y == 2 and y in vistos and y not in sitios) if d < 4 else (i == j and sitios[y] == j)
        fechas.append(i)
    print(f"Sector {sector}. Encuentro {j}, descenso {descenso}, terminación del "
          f"cotejo por vecino {fechas}, representante de {m.bit_length()} bits.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    args = p.parse_args()
    if not 3 <= args.desde <= args.hasta:
        p.error("Se requiere 3 ≤ desde ≤ hasta.")
    bordes(args.desde, args.hasta)
    exclusivo_512(3, 3, 6)
    exclusivo_512(7, 2, 1)
