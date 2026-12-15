"""Cuatro cifras ternarias frente a tres en las proyecciones de 66 bits."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sqlite3

from abcd import CORTES_CIFRAS, aviso_tres
from control_bandas_fase3 import FECHA
from control_cinco_fase3 import por_clases, proyectar
from control_firma_quinto import separacion
from control_reinicios import paso


def ejemplo(n):
    x,y,p,q = n,n+1,0,0
    for i in range(108):
        assert n<=x and 2*max(x,y)<=17*n
        assert (x==y)==(i==107)
        if i in (23,26):
            print('i, pesos, diferencia, banda, restos de tres y cuatro cifras',
                  i,p,q,y-x,500*x//n,x%27,x%81)
        if i<107:
            p,q = p+x%2,q+y%2
            x,y = paso(x),paso(y)
    assert p==q


def examinar(n):
    # El peso y las paridades del prefijo dan la altura límite y el
    # resto módulo 81, sin evaluar la altura física de aviso_tres.
    x,p,t = n,0,0
    tres = cuatro = corto = largo = 67
    for i in range(1,67):
        a = x%2
        p += a
        t = (3**a*t+a)*41%81
        x = paso(x)
        if i<=21:
            continue
        assert t==x%81 and p>=14
        if 500*3**p<=1013<<i:
            if t%27==20:
                tres = min(tres,i)
            if t==20:
                cuatro = min(cuatro,i)
        j = por_clases(i,n%(1<<i),x-3**p*(n>>i),p)
        if j<=5:
            largo = min(largo,i)
        if j<=4:
            corto = i
            break
    assert largo==min(corto,cuatro)
    return min(tres,corto),largo,corto


def verificar(base):
    separacion(66)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
        for h in (80,88,107,126):
            tabla = Counter()
            sql = """SELECT resto,cuatro,cinco,cantidad FROM fase3prefijos
                     WHERE fecha=? AND indice=?"""
            for r,u,v,n in db.execute(sql,(FECHA,h)):
                f,g,k = examinar(int(r))
                assert f==aviso_tres(int(r),u) and (g,k)==(v,u)
                tabla[f,g] += n
            assert tabla
            print('H, total, aviso en 23 por primera visita real',h,sum(tabla.values()),
                  sorted((j,n) for (i,j),n in tabla.items() if i==23))
            for k in CORTES_CIFRAS:
                exactos = sum(n for (_,j),n in tabla.items() if j<=k)
                falsos = sum(n for (i,j),n in tabla.items() if i<=k<j)
                print('K, visitas, avisos de más, pendientes reales',
                      k,exactos,falsos,sum(tabla.values())-exactos)
            if h==107:
                pesos = dict(db.execute(sql.replace('resto,cuatro,cinco,cantidad','resto,cantidad'),(FECHA,h)))
                for n in (102839577375057613550545968978939,119107362825679008354235307678715):
                    r = n%(1<<66)
                    assert n in proyectar(107,107,{r:pesos[str(r)]})
                    print('Origen y resto de 66 cifras',n,r)
                    ejemplo(n)
            if db.execute("SELECT 1 FROM fase3series WHERE serie='abc_quinto_cifras'").fetchone():
                for k in CORTES_CIFRAS:
                    fila = db.execute("""SELECT formula,copa FROM fase3variaciones WHERE
                        serie='abc_quinto_cifras' AND fecha=? AND indice=? AND plazo=?""",(FECHA,h,k)).fetchone()
                    assert fila==tuple(sum(n for par,n in tabla.items() if par[s]<=k) for s in (1,0))


if __name__=='__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base',type=Path,required=True)
    verificar(lector.parse_args().base)
