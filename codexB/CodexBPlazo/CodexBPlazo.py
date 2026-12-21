"""Codex B. Comprueba la estabilidad de todos los primeros de F4-274 y del testigo de 687."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path
import sys


def leer(archivo):
    with archivo.open() as a:
        for r in DictReader(a):
            yield {k:int(v) for k,v in r.items()}


def comprobar(op):
    sys.path[:0]=[str(op.cola.resolve()), str(op.centros.resolve())]
    from CodexBBandas import primera
    from CodexBEntradas import alzar
    from CodexBAmpliar import columna
    e=op.evidencia
    tabla=e/"siguientes"
    nodos={(r["padre"],r["t"]):1 for r in leer(tabla/"nuevos.csv")}
    for r in leer(tabla/"arboles.csv"):
        if r["nodo"]>1 and r["bandas"]>14:
            p=(r["padre"],r["t"])
            assert nodos[p]==1
            nodos[p]=r["nodo"]
    assert len(nodos)==1502
    activos={(r["padre"],r["t"]):(r["desde"],r["hasta"]) for r in leer(tabla/"plazos.csv") if r["desde"]>=0}
    assert len(activos)==7644
    with (op.centros/"CodexBColumnas.csv").open() as f:
        previos={int(r["id"]):int(r["b"]) for r in DictReader(f) if r["tipo"]=="minimos"}
    filas=0
    usados, antiguos=set(),set()
    for r in leer(tabla/"primeros.csv"):
        a=r["padre"]
        for b in range(15):
            t=r["nivel"+str(b)]
            desde,hasta=activos[a,t]
            assert desde<=b<=hasta
            if t==r["signo"]:
                assert previos[a]==hasta
                antiguos.add((a,t))
            else:
                assert (a,t) in nodos
            usados.add((a,t))
            filas+=1
    assert len(antiguos)==len(previos)==6142 and usados==set(activos) and set(nodos)==usados-antiguos and filas==102000
    print("Primeros de 373",filas,"distintos",len(usados),"previos",len(antiguos),"nuevos",len(nodos))
    hist=Counter()
    with op.salida.open("w") as f, op.columnas.open("w") as g:
        print("id,padre,t,desde,hasta,nodo,q,j,w",file=g)
        casos=[(r,t,n,389) for (r,t),n in sorted(nodos.items())]+[(287983,22345527,1,687)]
        for i,(r,t,n,J) in enumerate(casos,1):
            bajo,b=activos[r,t]
            inicial=r+589824*t
            x,j,z,w=alzar(inicial,J,b+2,n)
            assert 3**w>1<<j
            q=columna(x,z,j,w,b,primera)
            a=x+(3**(b+2)*q<<j)
            v=z+3**(w+b+2)*q
            assert primera(a,j,v,w,16)[0]==17
            if J==687:
                assert (b,a,w,v)==(14,13179928405231,434,24150747554578)
                assert (v>>1)==12075373777289<a and v%2==0
            print("plazo",i,14,n,a,j,v,w,file=f)
            print(i,r,t,bajo,b,n,q,j,w,sep=",",file=g)
            hist[j,q]+=1
    print("Fecha y elección de columna",sorted(hist.items()))


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    for nom in ("evidencia","centros","cola","salida","columnas"):
        p.add_argument("--"+nom,type=Path,required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    comprobar(p.parse_args())
