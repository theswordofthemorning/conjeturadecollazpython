"""Codex B. Reconstruye el primer parámetro por padre y vuelve a decidir las bandas."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path
import sys


def leer(archivo):
    with archivo.open() as f:
        for fila in DictReader(f):
            yield {k:int(v) for k,v in fila.items()}


def verificar(op):
    sys.path.insert(0,str(op.control.resolve()))
    from ventanaBandas import completar, recorrer, salto
    e=op.evidencia
    base={r["padre"]:r["t"] for r in leer(e/"minimos373.csv")}
    todos={}
    with (op.centros/"CodexBColumnas.csv").open() as f:
        for s in DictReader(f):
            if s["tipo"]=="minimos":
                p=int(s["id"])
                for b in range(1+int(s["b"])):
                    assert (p,b) not in todos
                    todos[p,b]=base[p]
    assert len(todos)==85025
    ultima=0
    with op.ampliadas.open() as f:
        for r,linea in zip(leer(op.columnas), f, strict=True):
            tipo,i,b,n,x,j,z,w=linea.split()
            i,b,n,x,j,z,w=map(int,(i,b,n,x,j,z,w))
            assert tipo=="plazo" and b==14
            assert (i,n,j,w)==(r["id"],r["nodo"],r["j"],r["w"])
            p,t,k=r["padre"],r["t"],r["hasta"]
            a=p+589824*t
            J=j-n.bit_length()+1
            if J==389:
                for u in range(r["desde"],k+1):
                    assert (p,u) not in todos
                    todos[p,u]=t
            else:
                assert (J,p,t)==(687,287983,22345527)
                assert salto(a,688)[0]<a
                ultima+=1
            origen,wp=salto(a,J)
            A,B,W,H=completar(a,origen,wp,J,k+2,n)
            q=r["q"]
            assert 0<=q<3**(14-k)
            assert (H,W)==(j,w) and 3**w>1<<j
            assert x==A+(3**(k+2)*q<<j) and z==B+q*3**(w+k+2)
            assert recorrer(x,z,w,j,16,14) is None
    assert len(todos)==102000 and ultima==1
    for r in leer(e/"siguientes"/"primeros.csv"):
        for b in range(15):
            assert todos.pop((r["padre"],b))==r["nivel"+str(b)]
    assert not todos
    print("Coinciden los 102000 primeros y se confirman las 1503 nuevas reservas iniciales")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    for opcion in ("control","evidencia","centros","columnas","ampliadas"):
        p.add_argument("--"+opcion, type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    verificar(p.parse_args())
