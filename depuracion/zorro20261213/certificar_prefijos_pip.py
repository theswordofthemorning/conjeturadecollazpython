"""Producir la tabla Lean de los 1544 prefijos con una sola salida garantizada."""
from argparse import ArgumentParser
from pathlib import Path
import json


def generar(ruta, destino):
    filas = [(n, k) for _, tipo, n, _, _, k, _ in map(
        json.loads, (ruta/'prefijos_pip_20261215.jsonl').read_text().splitlines()) if tipo == 'I']
    assert len(filas) == len({n%589824 for n, _ in filas}) == 1544
    texto = ['import BaseSalidaPIP', 'namespace RamaImpar.PIP',
             'set_option maxRecDepth 60000', 'set_option maxHeartbeats 270000000']
    lotes = []
    for i in range(0, len(filas), 16):
        parte = ', '.join(f'({b},{k})' for b, k in filas[i:i+16])
        nombre = f'paso{i}'
        lotes.append(nombre)
        texto.append(f'def {nombre} : List (Nat × Nat) := [{parte}]')
        texto.append(f'theorem {nombre}OK : {nombre}.all ladoSolo=true := by decide +kernel')
    texto.append('def casos : List (Nat × Nat) := ' + ' ++ '.join(lotes))
    texto.append('theorem sinSegundo : casos.all ladoSolo=true := by')
    texto.append('  simp only [casos,List.all_append,Bool.and_true,' +
                 ','.join(f'{l}OK' for l in lotes)+']')
    texto.extend(['#print axioms sinSegundo', 'end RamaImpar.PIP'])
    destino.write_text('\n'.join(texto)+'\n')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--destino', type=Path, required=True)
    args = parser.parse_args()
    generar(args.ruta, args.destino)
