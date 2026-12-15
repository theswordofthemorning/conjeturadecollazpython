"""Primera visita por presupuesto. Se detiene cada rama en la primera visita de un paso."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sqlite3

from control_aproximacion import antepasadas
from control_bandas_fase3 import FECHA
from control_cinco_fase3 import menor, proyectar
from control_picos import contar, piso
from control_reinicios import paso

EJEMPLO = 92006672007496341095360177033268757444582395


def cortar(i,r,x,p):
    return (p > 0 and x%3 == 2 and 0 < (2*x-1)//3 < r
            and 2*3**(p-1) <= 1<<i)


def primeras(r, d):
    fechas = [None]*12
    for i in range(1,d+1):
        j = menor(i,r % (1<<i))
        assert j > 0
        for k in range(j-1,12):
            if fechas[k] is None:
                fechas[k] = i
    assert fechas[0] == d
    return tuple(fechas)


def comprobar_ejemplo():
    n = EJEMPLO
    x,y,p,q = n,n+1,0,0
    visitas = []
    for i in range(146):
        assert n <= x and 2*max(x,y) <= 17*n and (x == y) == (i == 145)
        for m,j,_ in antepasadas(x):
            if j<=3 and 0<m<n:
                visitas.append((i,j,m))
        if i == 141:
            assert (q,y,x%81) == (p+1,3*x+2,59)
        if i == 145:
            assert p == q
            break
        p,q = p+x%2,q+y%2
        x,y = paso(x),paso(y)
    assert visitas[0] == (141,1,64016266852948802663968561572878236326999879)
    print('Primera visita física de hasta tres pasos en el ejemplo',visitas[0])


def comparar(db,h,grupos):
    if h>126:
        return
    anteriores = Counter()
    for n,uno,cuatro,cinco,doce in db.execute(
            'SELECT cantidad,uno,cuatro,cinco,doce FROM fase3prefijos WHERE indice=?',(h,)):
        anteriores[uno,cuatro,cinco,doce] += n
    ahora = Counter()
    for f,n in grupos.items():
        ahora[tuple(min(67,f[j-1]) for j in (1,4,5,12))] += n
    assert anteriores == ahora
    if h == 126:
        xs = db.execute("""SELECT resto FROM fase3clases WHERE serie='abc_tardias'
                            AND plazo=66 AND indice=126""")
        tardias = Counter(primeras(int(r),103) for r, in xs)
        assert tardias == Counter({f:n for f,n in grupos.items() if f[0]>66})


def control(base,hasta,salida):
    piso(hasta)
    comprobar_ejemplo()
    filas = []
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
        for h,n in sorted(contar(hasta).items()):
            ramas = proyectar(h,h-4,cortar=cortar)
            assert sum(ramas.values()) == n
            grupos = Counter()
            for (d,r),cantidad in sorted(ramas.items()):
                f = primeras(r,d)
                assert f[0] == f[1] == f[2]
                grupos[f] += cantidad
                filas.append(dict(fecha=FECHA,indice=h,resto=str(r),cantidad=cantidad,
                                  uno=d,tres=f[2],cuatro=f[3],cinco=f[4],doce=f[11],marca=h-4))
            comparar(db,h,grupos)
            print('H, clases, prefijos terminales, vectores de fechas',h,n,len(ramas),len(grupos))
            print('Plazo de cobertura total por J de 1 a 12',
                  [max(f[j] for f in grupos) for j in range(12)])
            print('Aporte de la fecha H−4 para J=1',sum(k for f,k in grupos.items() if f[0]==h-4))
            for j in (1,3,4,5,12):
                primeras_j = Counter()
                for f,k in grupos.items():
                    primeras_j[f[j-1]] += k
                print('J',j,'fechas y altas',sorted(primeras_j.items()))
            if h == 145:
                assert ramas[141,EJEMPLO%(1<<141)] == 1
    salida.write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in filas),encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta',type=int,choices=(126,145,164),required=True)
    parser.add_argument('--base',type=Path,required=True)
    parser.add_argument('--salida',type=Path,required=True)
    args = parser.parse_args()
    control(args.base,args.hasta,args.salida)
