"""¿Agotan los ocho vecinos la regla F tras una racha larga y 21 pasos?"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from control_rama_impar import inversas
from control_salida_ocho import reuniones
from verificar_salida_ocho import posible, adelantar


def anclas(ruta):
    vecinos = {r:l for r,*l in map(json.loads,(ruta/'vecinos_20261215.jsonl').read_text().splitlines())}
    inicio = {r:(y,p) for h,r,y,p,_ in map(json.loads,(ruta/'ramas_impares_20261215.jsonl').read_text().splitlines())
              if h==16}
    assert len(inicio)==6800 and vecinos.keys()==inicio.keys()
    print('k, filas sin visitante, exponente mínimo y máximo en h=28')
    for k in [*range(-6,0),*range(1,8)]:
        exponentes = Counter()
        for r,(y,p) in inicio.items():
            if k>0 and vecinos[r][k-1]:
                continue
            b = -(y+1)*pow(3,-p,4096)%4096
            q,e = divmod(y+1+b*3**p,4096)
            z = 3**(12-k)*q-1
            exponente = p+12-k
            assert not e and exponente>=22 and 0<z<3**exponente
            assert not list(inversas(z,exponente,28))
            assert not posible(z,exponente,28,9<<28)
            exponentes[exponente] += 1
        print(k,sum(exponentes.values()),min(exponentes),max(exponentes))
    for k in range(9,21):
        casos = list(reuniones(k))
        assert casos==([(21,2091214)] if k==9 else [])
    assert 3**9*2091215%2**21==3**8*2079341%2**21==582541
    print('En k=9 una salida W=582541, ya cubierta por k=8. Sin otras hasta k=20.')
    # Control directo de todos los residuos posibles para k≥9 con poda por
    # diferencia de peso. Cada letra del visitante aún puede aportar uno.
    for k in range(9,21):
        pila = [(0,0,0,0)]
        opciones = []
        while pila:
            h,r,u,v = pila.pop()
            if u+21-h<v+k:
                continue
            if h==21:
                if u==v+k and adelantar(r,21)==adelantar(3**k*(r+1)-1,21):
                    opciones.append(r)
                continue
            for d in range(2 if h else 1):
                a = r+(d<<h)
                pila.append((h+1,a,u+adelantar(a,h)%2,v+adelantar(3**k*(a+1)-1,h)%2))
        assert opciones==([2091214] if k==9 else [])


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio',type=Path,required=True)
    anclas(parser.parse_args().directorio)
