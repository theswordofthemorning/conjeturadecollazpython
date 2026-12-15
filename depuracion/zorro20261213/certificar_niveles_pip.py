"""Contrastar los derechos de nivel 2 a 8 en los lotes de FilasPIP."""
from argparse import ArgumentParser
from pathlib import Path


def generar(destino):
    texto = ['import FilasPIP', 'import TablaNivelesPIP', 'namespace RamaImpar.PIP',
             'set_option maxRecDepth 60000', 'set_option maxHeartbeats 410000000']
    lotes = [f'paso{i}' for i in range(0, 1544, 16)]
    for nombre in lotes:
        texto.append(f'theorem {nombre}Lados : {nombre}.all niveles=true := by decide +kernel')
    texto.append('theorem todosLados : casos.all niveles=true := by')
    texto.append('  simp only [casos,List.all_append,Bool.and_true,' +
                 ','.join(f'{l}Lados' for l in lotes)+']')
    texto.extend(['#print axioms todosLados', 'end RamaImpar.PIP'])
    destino.write_text('\n'.join(texto)+'\n')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--destino', type=Path, required=True)
    generar(parser.parse_args().destino)
