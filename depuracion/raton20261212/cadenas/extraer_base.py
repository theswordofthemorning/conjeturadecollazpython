"""Extraer las declaraciones que usa la prueba para compilarla sin las tablas del Ratón."""
from argparse import ArgumentParser
from pathlib import Path


BASE = Path(__file__).resolve().parent.parent


def tramo(nombre, inicio, fin):
    texto = (BASE/(nombre+'.lean')).read_text()
    primero = texto.index(inicio)
    return texto[primero:texto.index(fin, primero)].strip()


def declaraciones():
    return '\n\n'.join([
        '/- Extraído de los módulos locales por extraer_base.py. -/',
        tramo('Salidas', 'namespace Salidas', 'theorem paso'),
        tramo('Salidas', 'theorem abrir', 'theorem repetir')+'\nend Salidas',
        tramo('PuenteFases', 'namespace PuenteFases', 'theorem traslado')+'\nend PuenteFases',
        'namespace TresUnos\nopen Salidas\n'+tramo('TresUnos', 'def peso', 'theorem trasladar')+'\nend TresUnos',
        'namespace CambiosFantasma\nopen Salidas TresUnos\nopen PuenteFases (F referencia)',
        tramo('CambiosFantasma', 'def Sigue', 'def Parcial'),
        tramo('PrecioFantasma', 'structure Tramo', 'def cambios'),
        tramo('PrecioFantasma', 'theorem positivo', 'theorem recorrer')+'\nend CambiosFantasma',
        tramo('CuentaCamaleonas', 'namespace Camaleonas', 'def cuenta'),
        tramo('CuentaCamaleonas', 'theorem vuelta', 'def Cota'),
        tramo('CuentaCamaleonas', 'theorem igual', 'theorem peso_total')+'\nend Camaleonas',
    ])+'\n'


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--salida', type=Path, required=True)
    salida = argumentos.parse_args().salida
    with salida.open('x', encoding='utf-8') as fichero:
        fichero.write(declaraciones())
