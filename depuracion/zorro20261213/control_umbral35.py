"""Visitas al corte de 29. Árbol de los términos aditivos de las inversas."""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path

from control_espera29 import AQUI, N, inicial, trayectoria, escribir
from control_rama_impar import inversas

C = 1815560973
MAX_PARES = 29
UMBRALES = {13:35, 14:33, 15:30, 16:27, 17:25, 18:22}


def maximos():
    # Para p=13, el presupuesto se reduce a 2^e (3/2)^g ≤ 9·2^26.
    gs = []
    for e in range(MAX_PARES+1):
        g = 0
        while (3**(g+1)<<e) <= 9<<(26+g+1):
            g += 1
        gs.append(g)
    return gs


def cola():
    # Referencia aumentada −1 tras la primera inversión par.
    pila = [(-1,1,0)]
    tope = cantidad = 0
    while pila:
        a,e,f = pila.pop()
        cantidad += 1
        tope = max(tope,f)
        if e<MAX_PARES:
            pila.append((2*a-1,e+1,f))
        if a%3==0:
            pila.append((2*(a//3),e,f+1))
    return cantidad,tope


def recorrer(L,gs,limites):
    # Tras f impares y e pares el sitio aumentado vale
    # (2^(e+f)*3^(s+6+L-f)*q+D)/2^(29+L), mientras f≤s+6+L.
    escala = N<<L
    pila = [(C,0,0)] if L==0 else [(2*3**L*C-escala,1,0)]
    ceros = []
    filas = 0
    mayor = largo = -10**6
    testigo = (0,0,0)
    margen = -10**6
    while pila:
        D,e,f = pila.pop()
        filas += 1
        if D==0:
            ceros.append((e,f))
            continue
        tope = f-L-19+gs[e]
        if tope>mayor:
            mayor = tope
            testigo = (e,f,D)
        largo = max(largo,f-L-6)
        margen = max(margen,3*(f-L)-5*e)
        if f>=22+L+6:
            assert e>=18 and D%escala==0
            limites[f-L-6].add((e,D//escala))
        if e<MAX_PARES:
            pila.append((2*D-escala,e+1,f))
        if D%3==0:
            pila.append((2*(D//3),e,f+1))
    assert sorted(ceros)==([(23,6),(24,5)] if L==0 else [])
    assert mayor<35 and margen<=12
    return L,filas,mayor,largo,sorted(ceros),testigo,margen


def ultimas(limites):
    # En f=s+6+L, el término elevado es 2^(e-23)·X. El factor binario
    # que aún se permite es 9·2^(39-e).
    origenes = [(r,y+1,p) for h,r,y,p,_ in map(json.loads,
                (AQUI/'ramas_impares_20261215.jsonl').read_text().splitlines()) if h==16]
    assert len(origenes)==6800
    assert sorted(set(p for r,x,p in origenes))==list(UMBRALES)
    for p,umbral in UMBRALES.items():
        padres = [(r,x) for r,x,w in origenes if w==p]
        assert 100*16*3**(p+umbral-1+2)<=99*9*2**(45+umbral-1)
        assert 16*3**(p+umbral+2)>9*2**(45+umbral)
        pares = set.union(*(grupo for s,grupo in limites.items() if s>=umbral))
        vistos = 0
        for e,a in sorted(pares):
            if e+p>42:
                continue
            # Los factores negativos de dos se invierten módulo 3^p.
            modulo = 3**p
            factor = pow(2,e-23,modulo)
            for r,x in padres:
                objetivo = (x*factor+a-1)%modulo+modulo
                assert not any(inversas(objetivo,p,39-e)), (r,e,a)
                vistos += 1
        print('p, umbral, padres, pares, cruces descartados',p,umbral,len(padres),len(pares),vistos)


def borde():
    n,M,t,_ = inicial(91,34)
    y,w = trayectoria(n,79)
    assert w==51 and y+1==7703991+3**15*t
    m,j,B = next((m,j,B) for m,j,B in inversas(y,w+2,79) if 0<m<n)
    assert trayectoria(m,j)==(y,4) and 0<B<M
    print('Borde n, paso, t, m, pendiente, j, sitio',n,M,t,m,B,j,y)


def medir(salida):
    gs = maximos()
    limites = defaultdict(set)
    cantidad,tope = cola()
    assert tope==32 and max(gs)==49
    print('Referencia de cola, nodos y máximo de impares',cantidad,tope)
    cuenta = []
    for L in range(tope+1):
        cuenta.append(recorrer(L,gs,limites))
    assert sorted(limites)==list(range(22,45))
    print('L=0, nodos, último s por coste, último s por agotamiento',*cuenta[0][1:4])
    print('L=1 a 32, nodos y dos máximos',sum(l[1] for l in cuenta[1:]),
          max(l[2] for l in cuenta[1:]),max(l[3] for l in cuenta[1:]))
    print('Número de salidas por s',[(s,len(limites[s])) for s in sorted(limites)])
    print('Máximo de 3(f−L)−5e en L=0 y en 1 a 32',cuenta[0][-1],max(l[-1] for l in cuenta[1:]))
    ultimas(limites)
    borde()
    with (salida/'inversas_35_20261215.jsonl').open('w',encoding='utf-8') as archivo:
        for fila in cuenta:
            escribir(archivo,fila)
    with (salida/'frontera_35_20261215.jsonl').open('w',encoding='utf-8') as archivo:
        for s in sorted(limites):
            escribir(archivo,[s,sorted(limites[s])])


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    medir(parser.parse_args().salida)
