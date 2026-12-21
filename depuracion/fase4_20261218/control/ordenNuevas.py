"""Localizar los sucesores que estaban fuera de la unión al nivel de su cierre."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir, camino
from repartirRamas import Profunda
from saldoRacha import entrada, supervive, citado
from saldoIntervalo import invertir


def clasificar(op):
    q = Profunda(op)
    e = op.evidencia
    pares = {int(l.split()[0]) for l in op.pares.read_text().splitlines()}
    modos = {a['binario']:a['modo'] for a in leer(e/'avisos.csv')}
    citas = leer(e/'sociosMinimos.csv')+leer(e/'sociosCompletos.csv')
    nuevas = {(v['padre'],v['t']):v for v in leer(op.familias)}
    previos = {652644807919,142411890281151}
    grupos = Counter()
    filas = []
    for f in leer(e/'siguientes/arboles.csv'):
        r,t,n,b = (f[k] for k in ('padre','t','nodo','minimo'))
        if n!=1 or b>14:
            continue
        x = r+589824*t
        assert x < 2**389 and x not in previos and r%65536 != 65535
        l, w = camino(x,389)
        k,i,s = entrada(l,w,16)
        assert i<389
        a = r+589824*(t%3**b)
        z = camino(a,16)[0][-1]
        u,v = (3*z+z%3,w[16]+1) if s else (z//3,w[16]-1)
        toca = invertir(a,z,w[16],b) or invertir(a,u,v,b)
        assert toca == (k<=b)
        bits = -1
        if citado(x,r,b,citas):
            g = 1
        elif x%2**34 in pares:
            g = 2
        elif toca:
            g = 3
        else:
            bits = supervive(q,x,modos[r%65536])
            g = 4 if not bits else 0
        grupos[g] += 1
        if not g:
            assert not b and (r,t) in nuevas and nuevas[r,t]['signo']==s
        filas.append((r,t,b,i,s,k,bits,g))
    print('Nuevos, citas, parejas, columnas, trece tritos',sorted(grupos.items()))
    assert grupos == Counter({0:37,1:3,2:6,3:357,4:127})
    escribir(op.salida,'padre t nivel fecha signo columna mascara grupo',filas)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for c in ('evidencia','pares','inversas','familias','salida'):
        p.add_argument('--'+c,type=Path,required=True)
    p.set_defaults(tritos=13,respuestas=None)
    clasificar(p.parse_args())
