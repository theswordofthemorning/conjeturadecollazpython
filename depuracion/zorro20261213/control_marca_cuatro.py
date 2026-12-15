"""Antes de la primera marca de cuatro, excluir las visitas de uno."""
from argparse import ArgumentParser
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path

from control_franjas import construir, hijos, tapado
from control_reinicios import paso


def unir(bandas,nueva):
    # Unir también intervalos a distancia uno sólo amplía el conjunto.
    resultado = []
    for l,h in sorted(bandas+[nueva]):
        if not resultado or resultado[-1][1]+1<l:
            resultado.append((l,h))
        else:
            resultado[-1] = resultado[-1][0],max(resultado[-1][1],h)
    return resultado


def movimientos(tabla,estado,banda):
    z,c,t = estado
    for j,d,l,h,a in hijos(z,c,*banda):
        if tapado(tabla,j,d,l,h):
            continue
        w = (3**a*t+a)*41%81
        if w%3==2:
            if h<=750:
                continue
            l = max(l,750)
            if tapado(tabla,j,d,l,h):
                continue
        yield (j,d,w),(l,h),a


def terminal(estado,banda):
    return estado==(0,11,47) and banda[1]<=761


def filas(tabla):
    origen = (2,4,44)
    bandas = {origen:[(1140,1141)]}
    cola = deque([origen])
    while cola:
        estado = cola.popleft()
        for banda in bandas[estado]:
            for destino,nueva,_ in movimientos(tabla,estado,banda):
                if terminal(destino,nueva):
                    continue
                anterior = bandas.get(destino,[])
                fusion = unir(anterior,nueva)
                if anterior!=fusion:
                    bandas[destino] = fusion
                    cola.append(destino)
    return bandas


def palabras():
    for j in range(1,5):
        for r in range(1<<j):
            y,d = r,1
            for _ in range(j):
                ultimo = y%2
                d *= 3**ultimo
                y = paso(y)
            yield j,y,d,(y<<j)-d*r,ultimo


def verificar(tabla,bandas):
    # Invertir por clases de origen independientes de los cortes de Lean.
    opciones = list(palabras())
    finales = Counter()
    n = 1989627
    aristas = 0
    for estado in sorted(bandas):
        z,c,t = estado
        for banda in bandas[estado]:
            for destino,nueva,a in movimientos(tabla,estado,banda):
                j,d,w = destino
                x = 8100+t+81*((a-t)%2)
                y = 3*x+c if not z else (x+c)//3**(z-1)
                assert not z or 3**(z-1)*y==x+c
                X,Y = paso(x),paso(y)
                assert (j,d,w)==(z+a-y%2,Y-3*X if not j else 3**(j-1)*Y-X,X%81)
                if terminal(destino,nueva):
                    finales[estado,banda,destino,nueva,a] += 1
                    continue
                assert any(l<=nueva[0] and nueva[1]<=h for l,h in bandas[destino])
                aristas += 1
                # Ningún origen de hasta tres pasos es menor. Para cuatro
                # sólo se prueban palabras que cambian la última paridad.
                compatibles = [(k,A,U,f) for k,v,A,U,f in opciones if (w-v)%A==0]
                piso = max([Fraction(nueva[0],500)]+[Fraction(A,1<<k)
                            for k,A,U,f in compatibles if k<=3])
                for k,A,U,f in compatibles:
                    if k==4 and f!=a:
                        assert piso>=Fraction(A*n+U,16*n),(estado,banda,destino,nueva,a,A,U)
    print('Filas, aristas sin marca',sum(map(len,bandas.values())),aristas)
    print('Transiciones de la marca',dict(finales))


def cotas(tabla,bandas):
    # Conservar los intervalos de escala 500 y propagar además un
    # techo de escala 10^6. Cada iteración mira una entrada más atrás.
    origen = next((2,4,44,u,v) for u,v in bandas[2,4,44] if u<=1140 and v>=1141)
    topes = {(*e,u,v):2833334 if e[0]==0 else 8500000
             for e in bandas for u,v in bandas[e]}
    arcos = []
    for fila in topes:
        z,c,t,l,h = fila
        for destino,banda,a in movimientos(tabla,(z,c,t),(l,h)):
            siguiente = None if terminal(destino,banda) else next(
                (*destino,u,v) for u,v in bandas[destino] if u<=banda[0] and v>=banda[1])
            arcos.append((fila,siguiente,a))
    limites = topes.copy()
    for _ in range(13):
        nuevos = {origen:2282000}
        for fila,siguiente,a in arcos:
            y = min((3**a*limites[fila]+a+1)//2,topes.get(siguiente,2833334))
            nuevos[siguiente] = max(nuevos.get(siguiente,0),y)
        meta = nuevos.pop(None)
        assert nuevos.keys()==topes.keys()
        assert all(nuevos[k]<=limites[k] for k in nuevos)
        limites = nuevos
    assert meta<=1512821
    ramas = [(None,'')]
    for _ in range(12):
        ramas = [(s,str(a)+w) for k,w in ramas for s,t,a in arcos if t==k]
    print('Cota terminal por millón y entradas previas',meta,
          sorted({(s[0],w) for s,w in ramas}))
    return limites


def generar(salida):
    tabla = construir()
    bandas = filas(tabla)
    verificar(tabla,bandas)
    limites = cotas(tabla,bandas)
    lineas = ['/- Generado por control_marca_cuatro.py. -/','import AdelantoQuinto',
              'namespace Franjas.Cuarta','structure Estado extends Casilla where',
              '  tope : Nat','def filas : List Estado := [']
    for (z,c,t),lista in sorted(bandas.items()):
        for u,v in lista:
            lineas.append(f'  ⟨⟨{z},{c},{t},({u},{v}),0⟩,{limites[z,c,t,u,v]}⟩,')
    lineas[-1] = lineas[-1][:-1]+']'
    lineas.extend(['','end Franjas.Cuarta'])
    salida.write_text('\n'.join(lineas)+'\n',encoding='utf-8')


if __name__=='__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--salida',type=Path,required=True)
    generar(lector.parse_args().salida)
