"""Continuar sólo las clases de H=126 sin visita de hasta cuatro pasos al corte 66."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_cinco_fase3 import menor, proyectar
from control_reinicios import paso


def medir(n):
    x,y,p,q = n,n+1,0,0
    retorno = None
    fechas = {}
    for i in range(1,127):
        p,q = p+x%2,q+y%2
        x,y = paso(x),paso(y)
        assert x >= n and 2*max(x,y) <= 17*n
        assert (x == y and p == q) == (i == 126)
        if not retorno and x+1 == y and p == q:
            retorno = i
        t,r = divmod(n,1<<i)
        j = menor(i,r)
        for limite in (1,2,3,4,5,12):
            if j <= limite:
                fechas.setdefault(limite,i)
        if i in (85,103):
            X = x-t*3**p
            if i == 85:
                assert (p,q,j,X%27,y-3*x) == (54,55,4,20,11)
                m,b = (16*X-23)//27,16*3**51
            else:
                assert (p,q,j,X%27,y-3*x) == (65,66,1,11,4)
                m,b = (2*X-1)//3,2*3**64
            assert 0 < m < r and b < 1<<i
            u = m+b*t
            assert u < n
            for _ in range(j):
                u = paso(u)
            assert u == x
    assert retorno == 121
    return fechas


def continuar(base, salida):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        datos = db.execute("""SELECT resto,cantidad,cinco,doce FROM fase3prefijos
            WHERE fecha='2026-12-14' AND indice=126 AND cuatro=67""").fetchall()
    pesos = Counter({int(r): c for r,c,_,_ in datos})
    assert len(pesos) == sum(pesos.values()) == 51
    clases = proyectar(126,126,pesos)
    xs = sorted(clases)
    medidas = {n:medir(n) for n in xs}
    anteriores = {int(r):(a,b) for r,_,a,b in datos}
    for n,m in medidas.items():
        assert (min(67,m[5]),min(67,m[12])) == anteriores[n%(1<<66)]
    print('H=126, sin visitante de hasta cuatro pasos a fecha 66. Primer retorno en 121.')
    print('Mínimo representante',xs[0])
    print('Primeras fechas con 1, 2, 3, 4, 5, 12 pasos y cantidades')
    print(sorted(Counter(tuple(v[j] for j in (1,2,3,4,5,12)) for v in medidas.values()).items()))
    filas = []
    for nombre,a,b in [('tardias',1,4),('tardias_tres',3,4),('tardias_cinco',4,5)]:
        for plazo in (66,84,85,102,103,120):
            codigos = [int(medidas[x][a]<=plazo)+2*(medidas[x][b]<=plazo) for x in xs]
            fila = punto('abc_'+nombre,126,plazo,xs,codigos)
            filas.append(fila)
            print(nombre, plazo, 'F, unión, quedan', codigos.count(3),
                  len(xs)-codigos.count(0),codigos.count(0))
    salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                      encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    continuar(args.base,args.salida)
