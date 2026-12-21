"""Primer ancho en que alguna casilla admite todas las continuaciones de la criba."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from ceros import umbral, paso, trayectoria, directo, retrogrado


def sucesor(estado, j, bit):
    peso,resto,pide = estado
    pendiente = pide or peso <= umbral(j)
    if not bit and (peso < umbral(j+1) or resto == 1 and pendiente):
        return None
    return peso+bit,2 if bit else 3-resto,resto == 2 and pendiente


def seguros(fin):
    # Marcha atrás. Los dos hijos deben pertenecer a la fila siguiente.
    todo = {fin: {(w,r,e) for w in range(umbral(fin),fin+1)
                   for r in (1,2) for e in (False,True)}}
    for j in range(fin-1,15,-1):
        todo[j] = {estado for w in range(umbral(j),j+1)
                   for r in (1,2) for e in (False,True)
                   for estado in [(w,r,e)]
                   if all(sucesor(estado,j,b) in todo[j+1] for b in (0,1))}
    return todo


def primeros(w, a, fin, todo):
    # Doblar el número de terminaciones no es necesario.
    fila = Counter({(w,a,False):1})
    for j in range(16,fin+1):
        cuenta = sum(n for z,n in fila.items() if z in todo[j])
        if cuenta:
            return j-16, cuenta
        proxima = Counter()
        for z,n in fila.items():
            for b in (0,1):
                nuevo = sucesor(z,j,b)
                if nuevo is not None:
                    proxima[nuevo] += n
        fila = proxima
    raise ValueError((w,a,fin))


def inverso(padre, bits):
    # Invertir las paridades sin buscar los parámetros por fuerza bruta.
    x, w = trayectoria(padre,16)
    a = 0
    tres = 1
    for i,b in enumerate(bits):
        if b:
            a = 3*a + 2**i
            tres *= 3
    m = 2**len(bits)
    t = (-(a+tres*x[-1])*pow(tres*3**(w[-1]+2),-1,m))%m
    y = x[-1]+3**(w[-1]+2)*t
    for b in bits:
        assert y%2 == b
        y = paso(y)
    return t


def piloto(padre, fin, guardar):
    k = umbral(fin)-11+1
    x, w = trayectoria(padre,16)
    assert w[-1] == 11 and x[-1]%3 == 2
    candidatos = []
    for i in range(-1,k):
        bits = [1]*k
        if i >= 0:
            bits[i] = 0
        t = inverso(padre,bits)
        # En el caso óptimo los ceros de la continuación son el peor test.
        n = padre+589824*inverso(padre,bits+[0]*(fin-16-k))
        valores, pesos = trayectoria(n,fin)
        assert all(z%2 == 0 for z in valores[16+k:fin])
        estado = directo(valores,pesos,fin)
        pasa = retrogrado(valores,pesos,fin)
        assert (estado == fin+1) == pasa == (1 <= i <= k-2)
        if pasa:
            candidatos.append((t,i))
            for q in [0,1,2,3,2**(fin-16-k)-1]:
                z,v = trayectoria(padre+589824*(t+2**k*q),fin)
                assert retrogrado(z,v,fin)
    assert len(candidatos) == len(set(t for t,i in candidatos)) == k-2
    with guardar.open("w",encoding="utf-8") as f:
        print("t,indice_cero",file=f)
        for t,i in sorted(candidatos):
            print(t,i,sep=",",file=f)


def tabla(archivo, fin):
    assert umbral(fin-1) < umbral(fin)
    todo = seguros(fin)
    print("peso16,resto3,padres,ancho_minimo,casillas,casillas_al_corte")
    with archivo.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            w, a, n = (int(fila[k]) for k in ["peso16","resto3","padres"])
            k,cuantos = primeros(w,a,fin,todo)
            dificil = w==11 and a==2
            assert k == umbral(fin)-w+int(dificil)
            assert cuantos == (k-2 if dificil else 1)
            assert 4 <= k <= fin-18
            print(w,a,n,k,cuantos,cuantos*2**(fin-16-k),sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--fin", type=int, required=True)
    p.add_argument("--padre", type=int, required=True)
    p.add_argument("--guardar", type=Path, required=True)
    op = p.parse_args()
    assert 40 <= op.fin <= 1024
    tabla(op.tabla,op.fin)
    piloto(op.padre,op.fin,op.guardar)
