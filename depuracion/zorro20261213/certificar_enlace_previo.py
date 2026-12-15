"""Certificar la cota de 25 en la lista completa de padres de Ratón y Leonas."""
from argparse import ArgumentParser
from pathlib import Path
import json

from certificar_niveles import escribir_tabla


def generar(ruta,pendientes,destino):
    datos = {r:f'  ⟨{r},{n},{m},{H},{J}⟩' for r,H,n,m,J,_,_,_ in
             map(json.loads,(ruta/'enlace_previo_20261215.jsonl').read_text().splitlines())}
    escribir_tabla(datos,pendientes,destino,'EnlacePrevio',25)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    parser.add_argument('--destino',type=Path,required=True)
    args = parser.parse_args()
    generar(args.ruta,args.pendientes,args.destino)
