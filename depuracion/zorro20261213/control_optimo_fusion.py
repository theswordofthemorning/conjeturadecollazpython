"""Contraste físico de las clases tardías de H=107. Sólo lee afirmaciones.db."""
from argparse import ArgumentParser
from pathlib import Path
import json
import sqlite3

from control_bandas_fase3 import punto

from control_reinicios import paso


def seleccionar(base):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        clases = db.execute("""SELECT resto FROM fase3clases
            WHERE serie='abc_afines' AND indice=107 AND plazo=66""")
        tardias = {int(r) for r, in db.execute("""SELECT resto FROM fase3prefijos
            WHERE indice=107 AND doce=66""")}
        restos = sorted(int(r) for r, in clases if int(r) % (1<<66) in tardias)
    assert len(restos) == len(tardias) == 8
    return restos


def trayectoria(n):
    x,y,p,q = n,n+1,0,0
    sitios = []
    for i in range(108):
        assert n <= x and 2*max(x,y) <= 17*n and (x==y)==(i==107)
        if i<66:
            sitios.append(x)
        if i==66:
            m = (2*x-1)//3
            assert 0<m<n and paso(m)==x
        if i==107:
            assert p==q
            break
        p,q = p+x%2,q+y%2
        x,y = paso(x),paso(y)
    return sitios,m


def por_pasos(n,sitios,j):
    # Una inversión al sitio anterior ya se trató con todo su presupuesto.
    limites = [3**k*(n+1) for k in range(j+1)]
    nodos = 0
    anterior = None
    for x in sitios:
        pila = [(x,j)]
        while pila:
            u,k = pila.pop()
            nodos += 1
            assert u >= n
            if not k or u%3==0 or (u+1)<<k >= limites[k]:
                continue
            if k<j or 2*u!=anterior:
                pila.append((2*u,k-1))
            if u%3==2 and (k<j or (2*u-1)//3!=anterior):
                pila.append(((2*u-1)//3,k-1))
        anterior = x
    return nodos


def por_impares(n,sitios,j):
    # Si aparecen d inversas pares y luego una impar, la nueva
    # antepasada es (2^(d+1)*x-1)/3. Se incluyen también las vueltas
    # al sitio anterior. Una cola de pares sólo aumenta el valor.
    topes = [n-1]
    for _ in range(j):
        topes.append((3*topes[-1]+1)//2)
    pila = [(x,j) for x in sitios]
    nodos = 0
    while pila:
        x,k = pila.pop()
        nodos += 1
        assert x >= n
        if x%3==0:
            continue
        for largo in range(1 if x%3==2 else 2,k+1,2):
            u,resto = divmod((x<<largo)-1,3)
            assert not resto and u%2
            if u>topes[k-largo]:
                break
            pila.append((u,k-largo))
    return nodos


def control(base,j,salida):
    origenes = []
    for i,r in enumerate(seleccionar(base)):
        n = r+((-r*pow(1<<107,-1,3**70))%3**70 << 107)
        assert n%(1<<107)==r and n%3**70==0
        origenes.append(n)
        sitios,m = trayectoria(n)
        if i==0:
            print('Primer representante elegido y visitante en 66',n,m)
        print('Clase, presupuesto, nodos por pasos y por impares',r,j,
              por_pasos(n,sitios,j),por_impares(n,sitios,j),flush=True)

    if salida is not None:
        assert j==65
        filas = [punto('abc_optimo',107,k,origenes,[3*int(k>=66)]*len(origenes))
                 for k in (65,66)]
        salida.write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in filas),
                          encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,required=True)
    parser.add_argument('--pasos',type=int,choices=range(1,66),required=True)
    parser.add_argument('--salida',type=Path,help='Lote para el presupuesto de 65 pasos')
    args = parser.parse_args()
    control(args.base,args.pasos,args.salida)
