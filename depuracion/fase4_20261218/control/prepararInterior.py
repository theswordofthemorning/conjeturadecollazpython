"""Elevar los límites de dos verificadores sólo en un directorio nuevo."""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile


def preparar(destino):
    origen = Path(__file__).resolve().parent
    destino.mkdir()
    for nombre in ('directoAltura', 'consultaInicialB', 'repasarCasas'):
        copyfile(origen/(nombre+'.cpp'), destino/(nombre+'.cpp'))
    f = 'palabrasSigno.cpp'
    s = (origen/f).read_text(encoding='utf8')
    for a, b in [('assert(k>=10&&k<=13);', 'assert(k>=10&&k<=16);'),
                 ('vector<Ruta> palabras[16];', 'vector<Ruta> palabras[18];')]:
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)
    (destino/f).write_text(s, encoding='utf8')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    preparar(p.parse_args().destino)
