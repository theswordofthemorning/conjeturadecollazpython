"""Lectura finita de mínimos en el dominio ya probado por intervalo128.

Se comprueba en particular cuándo se ve otro candidato aunque el mínimo
real sea 1. Las tablas no se extrapolan. Las fechas son del mapa clásico.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import csv

MODULO = 589824


def paso(x):
    return 3*x+1 if x%2 else x//2


def acepta(x, d):
    ruta = []
    w = 0
    for j in range(16+d):
        if j >= 16:
            ruta.append((x,w,j))
        w += x%2
        x = paso(x) if not x%2 else paso(x)//2
    if 7863*w <= 4961*(16+d):
        return False
    s = 1
    for y,v,j in reversed(ruta):
        if y%3==1:
            s = y%2
        if 7863*(v+s-1) <= 4961*j:
            return False
    return True


def precalcular(padres, d, cantidad):
    # Las listas no guardan todos los sitios en orden. En cada destino
    # se conserva sólo el menor candidato que lo toca hasta la fecha d.
    lista = [1]
    for t in range(2**d):
        for r in padres:
            m = r+MODULO*t
            if acepta(m,d):
                lista.append(m)
    assert len(lista) == cantidad+1
    assert all(0<m<2**(20+d) for m in lista)
    tabla = {}
    for m in sorted(lista,reverse=True):
        y = m
        for _ in range(d+1):
            tabla[y] = m
            y = paso(y)
    return tabla


def consultar(x, tablas):
    assert 1<=x<75497472
    l = x.bit_length()-1
    d = max(l.bit_length()-1,0)
    temprano = 72282*l//10000
    plazo = (72283*(l+1)+9999)//10000
    tabla = tablas[d]
    menor = corto = 0
    for i in range(plazo+1):
        m = tabla.get(x)
        if m and (not menor or m<menor):
            menor = m
        if i==temprano:
            corto = menor
        if menor == 1:
            if i<=temprano:
                corto = 1
            break
        x = paso(x)
    return corto,menor


def fila(tipo, indice, muestra, tablas):
    datos = Counter()
    for x in muestra:
        c,v = consultar(x,tablas)
        assert not c or 0<v<=c
        datos[0,min(c,2)] += 1
        datos[1,min(v,2)] += 1
        datos[2] += int(c!=v)
    for i in (0,1):
        assert sum(datos[i,j] for j in range(3)) == len(muestra)
    return [tipo,indice,len(muestra)] + [datos[i,j] for i in (0,1) for j in range(3)] + [datos[2]]


def ejecutar(padres, uniformes, periodos, naturales):
    assert 1<=periodos<=128 and 1<=naturales<75497472
    lista = [int(s.split()[0]) for s in padres.read_text().splitlines()]
    assert len(lista)==len(set(lista))==6800
    with uniformes.open() as f:
        cantidades = {int(a["bits"]):int(a["con_signo"]) for a in csv.DictReader(f)}
    tablas = [precalcular(lista,i,cantidades[i]) for i in range(5)]
    print("serie,t,tamano,breve_0,breve_1,breve_otro,largo_0,largo_1,largo_otro,cambios")
    print(*fila("natural",0,range(1,naturales+1),tablas),sep=",")
    for t in range(periodos):
        print(*fila("padres",t,[r+MODULO*t for r in lista],tablas),sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres",type=Path,required=True)
    p.add_argument("--uniformes",type=Path,required=True)
    p.add_argument("--periodos",type=int,required=True)
    p.add_argument("--naturales",type=int,required=True)
    ejecutar(**vars(p.parse_args()))
