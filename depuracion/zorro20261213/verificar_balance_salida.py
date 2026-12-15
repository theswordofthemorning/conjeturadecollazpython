"""Cotejo por orígenes con los candidatos enteros binarios, incluidos sus bordes."""
from argparse import ArgumentParser
import json
from pathlib import Path
import sqlite3
import numpy as np

from control_cortes import desde_origenes
from verificar_salida_ocho import salidas, adelantar


def comprobar(ruta, base):
    datos = [json.loads(l) for l in (ruta/'vecinos_20261215.jsonl').read_text().splitlines()]
    votos = salidas(ruta)
    orden = np.arange(len(votos))
    registros = [json.loads(l) for l in (ruta/'balance_salida_20261215.jsonl').read_text().splitlines()]
    assert [p['plazo'] for p in registros]==[16,17,18,19]
    total = 6800*2**28
    mascara = {r:sum(1<<i for i,v in enumerate(l) if v) for r,*l in datos}
    base16 = set(r%65536 for r in mascara)
    for fila in registros:
        h = fila['plazo']
        restos = {r+d*65536 for r in base16 for d in range(2**(h-16))}
        mejores = {n for n,v in desde_origenes(restos,h).items() if any(v)}
        frecs = {}
        for s in range(1,9):
            e = max(h-16-s,1)
            for m in set(mascara.values()):
                aciertos = votos&m&((1<<s)-1)!=0
                frecs[s,m] = np.bincount(orden[aciertos]%(1<<(e-1)),minlength=1<<(e-1))
        cruces = [0]*4
        for r,m in mascara.items():
            if not h-16:
                assert not mejores
            for d in range(1<<(h-16)):
                n = r+589824*d
                f = n%2**h in mejores
                x = adelantar(n,16)+1
                if x%2**(h-16):
                    s = (x&-x).bit_length()-1
                    b = 0
                    if s:
                        w = 3**s*(x>>s)%2**(h-16-s)
                        b = int(frecs[s,m][w//2])<<(7-s)
                else:
                    b = sum(int(frecs[s,m][0])<<max(0,7-s) for s in range(max(1,h-16),9))
                cruces[f] += (1<<(28-(h-16)))-b
                cruces[f+2] += b
        x,y,z,t = cruces
        assert sum(cruces)==total==fila['total']
        assert (fila['formula'],fila['copa'],fila['ambas'])==(y+t,z+t,t)
        print(h,'ninguna, anterior sola, nueva sola y ambas',x,y,z,t)
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
            db.row_factory = sqlite3.Row
            puntos = db.execute("SELECT serie,fecha,indice,plazo,total,formula,copa,ambas FROM fase3conteos WHERE serie='cruce_salida' ORDER BY plazo")
            assert registros==[dict(p) for p in puntos]
            print('SQLite, cuatro cruces comprobados.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio',type=Path,required=True)
    parser.add_argument('--base',type=Path)
    opciones = parser.parse_args()
    comprobar(opciones.directorio,opciones.base)
