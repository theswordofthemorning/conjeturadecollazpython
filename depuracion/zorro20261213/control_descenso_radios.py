"""¿Se reúne con un origen menor antes de que la propia órbita baje del origen?"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
import json

from control_copa_radios import contar, disponibles
from control_meseta import iterar
from control_salida_ocho import escribir

M = 589824


def ramas(g,d):
    # El signo de g conserva el lado del origen. La diferencia es
    # 3^max(0,-g) por el otro sitio menos 3^max(0,g) por el centro.
    for u in (0,1):
        v = (u+d)%2
        h = g+v-u
        a = max(0,-h)
        e = a+v-max(0,-g)
        assert e in (0,1)
        z = (3**e*d+3**a*v-3**max(0,h)*u)//2
        yield h,z,u


def clasificador(L):
    @cache
    def despues(l,w):
        if 3**w<1<<(16+L-l):
            return 0
        if l==0:
            return 1
        return despues(l-1,w)+despues(l-1,w+1)

    @cache
    def seguir(l,g,d,w):
        if 3**w<1<<(16+L-l):
            return 0,0,(1<<l if g==d==0 else 0)
        if g==d==0:
            return despues(l,w),1<<l,0
        if not contar(abs(g),d if g>0 else -d if g<0 else abs(d),l):
            return 0,0,0
        fin = antes = empate = 0
        for j,e,u in ramas(g,d):
            a,b,c = seguir(l-1,j,e,w+u)
            fin += a
            antes += b
            empate += c
        return fin,antes,empate

    def evaluar(X,d,h,w):
        u,s = iterar(X,h)
        v,k = iterar(X+d,h)
        g = k-s
        D = 3**max(0,-g)*v-3**max(0,g)*u
        return seguir(L-h,g,D,w+s)
    return evaluar


def elegir(fila,L,X,h,evaluar):
    r,x,w,a,b,_,(_,d,j,m,B),t = fila
    for i in range(h,L):
        if not evaluar(X,d,i+1,w)[0]:
            X += 1<<i
    u = t+(X-x-3**(w+2)*t)*pow(3,-(w+2),1<<L)%(1<<L)
    n = r+M*u
    menor = m+B*u
    assert 0<menor<n and all(iterar(n,i)[0]>n for i in range(1,17+L))
    A = iterar(n,16)[0]
    z = next(i for i in range(L+1) if iterar(A,i)==iterar(A+d,i))
    y = iterar(n,16+z)[0]
    assert y==iterar(menor,j+z)[0]
    return [u,n,menor,z,y]


def ejecutar(salida,L):
    radios = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    totales = {r:q[-1] for r,q,_ in map(json.loads,(salida/'copa_radios_20261215.jsonl').read_text().splitlines())}
    assert L==36
    evaluar = clasificador(L)
    acumulado = Counter()
    padres = Counter()
    with (salida/'descenso_radios_20261215.jsonl').open('w') as f:
        for fila in radios:
            r,x,w,a,b,_,(_,d,j,m,B),t = fila
            assert all(3**iterar(r,i)[1]>1<<i for i in range(1,17))
            h,casos = disponibles(d,a,b)
            assert 6*abs(d)>=1<<(h-1)
            tot = [0,0,0,0]
            ejemplo = None
            for X,(g,z) in casos:
                votos = contar(g,z,L-h)
                tot[0] += votos
                if not votos or any(3**(w+iterar(X,i)[1])<1<<(16+i) for i in range(1,h)):
                    continue
                fin,antes,empate = evaluar(X,d,h,w)
                assert 0<=fin<=antes<=antes+empate<=votos
                if fin and ejemplo is None:
                    ejemplo = elegir(fila,L,X,h,evaluar)
                tot[1] += fin
                tot[2] += antes
                tot[3] += empate
            assert tot[0]==totales[r]
            for i,c in enumerate(tot):
                acumulado[i] += c
                padres[i] += int(c>0)
            escribir(f,[r,tot,ejemplo])
    print('Cualquier encuentro, sin bajada hasta el final, reunión antes de bajar, empate')
    print('Clases',*[acumulado[i] for i in range(4)])
    print('Padres',*[padres[i] for i in range(4)])


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--plazo',type=int,required=True)
    args = parser.parse_args()
    ejecutar(args.salida,args.plazo)
