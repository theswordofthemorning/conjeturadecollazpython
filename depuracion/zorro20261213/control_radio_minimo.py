"""Radios exactos de visita en el corte 16 por clases binarias del visitante."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import json

from control_desplazados import binario
from control_pares_separados import padres
from control_salida_ocho import escribir

AQUI = Path(__file__).resolve().parent
M = 9 << 16


def palabras():
    # m=b+2^j*z, 1<=b<=2^j. Cada resto aparece una sola vez.
    tablas = defaultdict(list)
    capa = [(1, 0)]
    for j in range(20):
        siguiente = []
        segundo = []
        for b, (y, v) in enumerate(capa, 1):
            if (1 << j)*3**max(0,14-v) <= M:
                tablas[j,v].append((y,b))
            for fila, u in ((siguiente,y),(segundo,y+3**v)):
                fila.append(((3*u+1)//2 if u%2 else u//2,v+u%2))
        capa = siguiente+segundo
    return tablas


def minimos(r, x, w, tablas):
    # A parámetro cero se exige 0<m<r. En la cola basta B<M
    # o B=M y m<r. El intercepto m de la cola puede ser negativo.
    inicial = final = None
    for (j,v), lista in tablas.items():
        if v>w+2:
            continue
        paso = 1 << j
        B = paso*3**(w+2-v)
        if B>M:
            continue
        alto = 3**v
        for y,b in lista:
            z = (x-y)//alto
            tope = (r-1-b)//paso
            for k in (z,z+1):
                u = min(k,tope) if B == M else k
                d = y+alto*u-x
                assert d
                fila = abs(d),d,j,b+paso*u,B
                if final is None or fila<final:
                    final = fila
                if tope>=0:
                    u = max(0,min(k,tope))
                    d = y+alto*u-x
                    assert d
                    fila = abs(d),d,j,b+paso*u,B
                    if inicial is None or fila<inicial:
                        inicial = fila
    assert final[0] <= 3**w
    return inicial, final


def umbral(r, m, B):
    t = max(0,(-m)//B+1)
    if B<M:
        t = max(t,(m-r)//(M-B)+1)
    assert 0<m+B*t<r+M*t
    assert t==0 or not 0<m+B*(t-1)<r+M*(t-1)
    return t


def ejecutar(salida):
    faltan = {r for r,_,_,f in map(json.loads,(AQUI/'desplazados_20261215.jsonl').read_text().splitlines()) if not f}
    datos = [(r,x,w) for r,x,w in padres() if r in faltan]
    assert len(datos) == len(faltan) == 1918 and min(w for r,x,w in datos) == 12
    tablas = palabras()
    niveles = {r:sum(1<<i for i,v in enumerate(visitas) if v)
               for r,*visitas in map(json.loads,(AQUI/'vecinos_20261215.jsonl').read_text().splitlines())}
    seis = {json.loads(l)[3] for l in (AQUI/'visitas_menos_uno_20261215.jsonl').read_text().splitlines()}
    assert faltan.isdisjoint(seis)
    previo = {a:binario(a) for a in {r%65536 for r in faltan}}
    resumen = defaultdict(list)
    with (salida/'radios_minimos_20261215.jsonl').open('w') as f:
        for r,x,w in datos:
            inicial, final = minimos(r,x,w,tablas)
            radio,d,j,m,B = final
            t = umbral(r,m,B)
            assert inicial is None or inicial[0]>128 and inicial[0]>=radio
            escribir(f,[r,x,w,previo[r%65536],niveles[r],inicial,final,t])
            resumen[w].append((radio,inicial and inicial[0],t))
    print('Peso, padres, radios extremos, sin visita inicial, radio menor al esperar y umbrales')
    for w,grupo in sorted(resumen.items()):
        radios = [a for a,b,t in grupo]
        print(w,len(grupo),min(radios),max(radios),sum(not b for a,b,t in grupo),
              sum(b is not None and a<b for a,b,t in grupo),sorted(Counter(t for a,b,t in grupo).items()))
    print('Radio y padres con visitante en la cola')
    for D in (128,256,1024,4096,65536,2**20,2**24):
        print(D,sum(a<=D for grupo in resumen.values() for a,b,t in grupo))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    ejecutar(parser.parse_args().salida)
