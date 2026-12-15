"""Mismo origen, ocho posibles visitantes tras el primer par desde T^16."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from control_bandas_fase3 import punto
from control_rama_impar import inversas

AQUI = Path(__file__).resolve().parent
PADRE = 9 << 16
PLAZO = 21


def escribir(archivo, dato):
    print(json.dumps(dato, separators=(',', ':')), file=archivo)


def vecinos(salida):
    mapa = {}
    for h, r, y, p, _ in map(json.loads, (AQUI/'ramas_impares_20261215.jsonl').read_text().splitlines()):
        if h == 16:
            mapa[r] = y,p
    assert len(mapa) == 6800
    origenes = sorted(mapa)
    testigos = {}
    for r in origenes:
        y,p = mapa[r]
        lista = []
        for k in range(1,9):
            # T^16(n)+1 es múltiplo de 2^k. El parámetro del padre es d+2^k*t.
            d = -(y+1)*pow(3**p,-1,1<<k) % (1<<k)
            a = r+PADRE*d
            z = ((y+1+d*3**p)>>k)-1
            assert 0<z<3**p and ((z+1)<<k)==y+1+d*3**p
            v = next(([m,j,b] for m,j,b in inversas(z,p,16+k) if 0<m<a), None)
            lista.append(v)
        testigos[r] = lista
    with (salida/'vecinos_20261215.jsonl').open('w',encoding='utf-8') as f:
        for r in origenes:
            escribir(f,[r,*testigos[r]])
    print('k, con el propio k, con algún nivel hasta k, nuevos')
    with (salida/'clases_vecinos_20261215.jsonl').open('w',encoding='utf-8') as f:
        anteriores = 0
        for k in range(1,9):
            codigos = [int(bool(l[k-1]))+2*int(any(l[:k])) for l in testigos.values()]
            fila = punto('abc_vecinos',16,k,origenes,codigos)
            fila['fecha'] = '2026-12-15'
            escribir(f,fila)
            unidos = sum(c>=2 for c in codigos)
            print(k,codigos.count(3),unidos,unidos-anteriores)
            anteriores = unidos
    mascara = {r:sum(int(bool(v))<<i for i,v in enumerate(l)) for r,l in testigos.items()}
    print('Máscaras de los padres',sorted(Counter(mascara.values()).items()))
    print('Sólo octavo nivel', [r for r,m in mascara.items() if m==128])
    return mascara


def reuniones(k):
    # El parámetro es z par, el sitio bajo tras salir. El alto es 3^k(z+1)-1.
    pila = [(0,0,0,3**k-1,0,k)]
    potencias = [3**a for a in range(PLAZO+10)]
    while pila:
        h,r,x,y,a,b = pila.pop()
        if a==b and x==y:
            yield h,r
            continue
        if abs(a-b)>PLAZO-h or h==PLAZO:
            continue
        for d in range(2 if h else 1):
            u,v = x+potencias[a]*d,y+potencias[b]*d
            e,f = u%2,v%2
            xx = (3*u+1)//2 if e else u//2
            yy = (3*v+1)//2 if f else v//2
            pila.append((h+1,r+(d<<h),xx,yy,a+e,b+f))


def salidas(salida):
    votos = bytearray(1<<(PLAZO-1))
    print('k, primer plazo, primer z encontrado, casos, nuevos, unión')
    for k in range(1,9):
        previo = votos.count(0)
        bit = 1<<(k-1)
        primero = (PLAZO+1,0)
        cuenta = 0
        for h,r in reuniones(k):
            primero = min(primero,(h,r))
            # Un solo W impar para todos los visitantes, incluso si cambia k.
            w = 3**k*(r+1) % (1<<h)
            for i in range(w//2,len(votos),1<<(h-1)):
                assert not votos[i]&bit
                votos[i] |= bit
                cuenta += 1
        print(k,*primero,cuenta,previo-votos.count(0),len(votos)-votos.count(0))
    histograma = Counter(votos)
    datos = dict(plazo=PLAZO, sha256=hashlib.sha256(votos).hexdigest(),
                 parejas=sorted(histograma.items()))
    (salida/'cruces_salida_20261215.json').write_text(json.dumps(datos,indent=2)+'\n')
    return histograma


def cruzar(padres, sitios):
    total = 1<<(PLAZO-1)
    print('s, con visita, con primer k, con cualquiera, ganancia sobre el primero')
    acumulado = Fraction()
    for s in range(1,9):
        masas = Counter(v&((1<<s)-1) for v in padres.values())
        primero = sum(c*d for v,c in masas.items() for w,d in sitios.items() if v&-v&w)
        union = sum(c*d for v,c in masas.items() for w,d in sitios.items() if v&w)
        print(s,len(padres)-masas[0],primero,union,union-primero)
        acumulado += Fraction(union,(len(padres)*total)<<(s+1 if s<8 else 8))
    print('Ley por salida fija',len(padres)*total)
    print('Cobertura de los padres',acumulado,float(acumulado))
    for v in sorted(set(padres.values())):
        print('Máscara, casos para s≥8',v,sum(c for w,c in sitios.items() if v&w))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    opciones = parser.parse_args()
    cruzar(vecinos(opciones.salida),salidas(opciones.salida))
