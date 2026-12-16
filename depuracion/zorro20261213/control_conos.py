"""Prueba pequeña independiente y rechazo de certificados alterados."""
from argparse import ArgumentParser
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
from comprobar_conos import comprobar


def controlar(bloque):
    filas = (1467, 625, 959, 1259, 634, 1867, 1436, 542, 1453)
    # Verificar los 27 representantes sin tomar mínimos ni redondear raíces.
    for a in range(2, 81, 3):
        u = (4*a-2)//3 if a % 9 == 2 else (2*a-1)//3
        otro = {2: 14117462, 5: 0, 8: 21398072}[a % 9]
        principal = 7302707*filas[(4*a % 27)//3]
        assert principal+otro*filas[(u % 27)//3] >= 2**24*filas[(a % 27)//3]
    with TemporaryDirectory() as directorio:
        destino = Path(directorio)/'prueba.bin'
        def leer(vector):
            destino.write_bytes(pack('<'+'I'*len(vector), *vector))
            comprobar(destino, 3, Fraction(3, 5), bloque)
        leer(filas)
        for mal in [(0,)+filas[1:], (2**32-1,)+filas[1:], filas[:-1]]:
            try:
                with redirect_stdout(StringIO()):
                    leer(mal)
            except ValueError as error:
                print('Rechazo correcto', error)
            else:
                raise AssertionError(mal)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--bloque', type=int, required=True)
    controlar(**vars(p.parse_args()))
