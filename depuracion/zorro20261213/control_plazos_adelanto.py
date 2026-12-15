"""Contar padres con algún testigo hasta H, sin sumar las masas de sus subclases."""
from argparse import ArgumentParser
from pathlib import Path
import json

from control_salida_ocho import escribir


def ejecutar(ruta):
    niveles = {v[0]:v[8] for v in map(json.loads,(ruta/'adelanto_niveles_20261215.jsonl').read_text().splitlines())}
    directas = {v[0]:v[1] for v in map(json.loads,(ruta/'enlace_previo_20261215.jsonl').read_text().splitlines())}
    assert niveles.keys()==directas.keys() and len(niveles)==6800
    assert all(16<directas[r]<=niveles[r]<=50 for r in niveles)
    with (ruta/'plazos_adelanto_20261215.jsonl').open('w') as f:
        for H in range(16,51):
            A = {r for r,k in niveles.items() if k<=H}
            B = {r for r,k in directas.items() if k<=H}
            escribir(f,dict(serie='plazos_adelanto',fecha='2026-12-15',indice=H,plazo=8,
                             total=len(niveles),formula=len(A),copa=len(B),ambas=len(A&B)))
            if H in (16,19,22,24,25,49,50):
                print('Corte, ocho niveles, F, intersección',H,len(A),len(B),len(A&B))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    ejecutar(parser.parse_args().ruta)
