"""Recorrido físico de todos los visitantes que pueden mejorar un mínimo."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import json
import numpy as np

from control_cortes import desde_origenes
from verificar_bloques import avanza

AQUI = Path(__file__).resolve().parent
M = 589824


def candidatos():
    # En t=1, 0<m+B<=19*M/9 para todo |d|<=3^w.
    origenes = np.arange(1,19*M//9+1,dtype=np.int64)
    y = origenes.copy()
    pesos = np.zeros_like(y)
    opciones = defaultdict(list)
    for j in range(20):
        for v in range(j+1):
            if 2**j*3**max(0,14-v)>M:
                continue
            indices = (pesos == v).nonzero()[0]
            destinos = y[indices]
            for w in range(max(v-2,12),17):
                B = (1<<j)*3**(w+2-v)
                if B<=M:
                    opciones[w].append((j,B,indices+1,destinos))
        bit = y&1
        pesos += bit
        y = (y>>1)+bit*(y+1)
    return opciones


def buscar(opciones,r,x,w,t):
    destino = x+t*3**(w+2)
    limite = M*t+r
    mejor = None
    for j,B,n,y in opciones[w]:
        hasta = n.searchsorted(limite) if not t or B==M else len(n)
        if not hasta:
            continue
        distancia = np.abs(y[:hasta]-destino)
        radio = int(distancia.min())
        if mejor is not None and mejor[0]<radio:
            continue
        for i in np.flatnonzero(distancia==radio):
            fila = [radio,int(y[i])-destino,j,int(n[i])-B*t,B]
            if mejor is None or fila<mejor:
                mejor = fila
    return mejor


def verificar(salida,pendientes):
    padres = set(json.loads(pendientes.read_text()))
    exitos = {r for r,_,_,f in map(json.loads,(AQUI/'desplazados_20261215.jsonl').read_text().splitlines()) if f}
    filas = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    assert len(filas)==1918 and [f[0] for f in filas]==sorted(padres-exitos)
    opciones = candidatos()
    ocupados = defaultdict(int)
    entradas = {f[0]%65536+i*65536 for f in filas for i in range(8)}
    for n,b in desde_origenes(entradas,19).items():
        if any(b):
            ocupados[n%65536] |= 1 << (avanza(n,16)[0]%8)
    codigos = {r:int(''.join('1' if v else '0' for v in reversed(resto)),2)
               for r,*resto in map(json.loads,(AQUI/'vecinos_20261215.jsonl').read_text().splitlines())}
    diferentes = []
    for r,x,w,a,b,inicial,final,t in filas:
        assert avanza(r,16)==(x,w) and a==ocupados[r%65536] and b==codigos[r]
        assert inicial==buscar(opciones,r,x,w,0) and final==buscar(opciones,r,x,w,1)
        radio,d,j,m,B = final
        assert 0<radio<=3**w and t in (0,1) and (0<m<r)==(t==0)
        for k in (t,t+1,19):
            origen = r+M*k
            menor = m+B*k
            y,v = avanza(menor,j)
            assert 0<menor<origen and avanza(origen,16)==(y-d,w)
            assert v<=w+2 and B==2**j*3**(w+2-v)<=M
        if inicial!=final:
            diferentes.append((r,inicial and inicial[0],d,t))
    print('Control físico en t=0 y t=1 con',19*M//9,'orígenes y 20 relojes')
    print('Mínimos revisados',len(filas),'Cambios (padre, radio inicial, d final, umbral)',diferentes)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    args = parser.parse_args()
    verificar(args.salida,args.pendientes)
