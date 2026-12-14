"""Extrae una copia portátil de las definiciones y pruebas sin alterar el mapa."""
import argparse
from pathlib import Path


BASE = Path(__file__).resolve().parent


def tramo(fichero, inicio, fin=None):
    texto = (BASE/(fichero+'.lean')).read_text()
    a = texto.index(inicio)
    b = texto.index(fin, a) if fin else len(texto)
    return texto[a:b].strip()


def certificado():
    return '\n\n'.join([
        '/- Corte autónomo de la prueba del laboratorio. Lean 4.32.2.\n'
        '   Generado por generar_certificado_rozier.py. No requiere Mathlib ni abc.\n'
        '   CotaUno es LBH con q=j-1 y C=1 después de eliminar denominadores. -/',
        tramo('Salidas', 'namespace Salidas', 'theorem paso')+'\nend Salidas',
        'namespace TresUnos\nopen Salidas\n'+tramo('TresUnos', 'def peso', 'theorem trasladar')
        +'\nend TresUnos',
        'namespace InicioTernario\nopen Salidas TresUnos\n'
        +tramo('InicioTernario', 'theorem peso_suma', 'theorem cotas')+'\nend InicioTernario',
        tramo('CasoRozier', 'namespace CasoRozier', 'def A :=')+'\nend CasoRozier',
        tramo('ContraejemploRozier', 'namespace ContraejemploRozier')
    ])+'\n'


def main():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument('--salida', type=Path, required=True)
    args = opciones.parse_args()
    args.salida.write_text(certificado())


if __name__ == '__main__':
    main()
