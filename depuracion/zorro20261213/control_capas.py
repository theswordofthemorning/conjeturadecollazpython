"""Certificado de primeras visitas físicas con j≤i y presupuestos 1/3 y 5/15."""
from argparse import ArgumentParser
from collections import Counter, deque
from pathlib import Path

from control_franjas import construir, hijos, tapado
from control_reinicios import paso


def terminal(s,t,v):
    if t%3==2 and v<=750:
        return 1
    if s==5:
        if t%27==20 and v<=843:
            return 4
        if t%81==20 and v<=1265:
            return 5
    return 0


def comprobar(m,t,l,a,s,J):
    # Cada palabra inversa da 2^j x=3^p u+C. Poner D=3^p.
    # Si todos los antecesores cortos están por encima del suelo,
    # cada uno impone una cota adicional para 500 x/n.
    pila = [(0,1,0,l*1989627)]
    vistos = 0
    while pila:
        j,D,C,L = pila.pop()
        vistos += 1
        if j<=s:
            # x=(D u+C)/2^j ≥ D n/2^j, usamos cotas por abajo.
            L = max(L, (D*500*1989627) >> j)
        else:
            # 2^j*500 x/n ≥ 500 D + 500 C/n basta para u≥n.
            assert L << j >= 500*(D*1989627+C), (m,t,l,a,s,J,j,D,C,L)
        if j==J:
            continue
        for b in (0,1):
            if not j and a==b:
                continue
            E,B = D*3**b,2*C+b*D
            # Si x=t módulo m, la ecuación del numerador ha de
            # ser compatible módulo el menor de m y E.
            if ((t << (j+1))-B) % min(m,E)==0:
                pila.append((j+1,E,B,L))
    return vistos


def encerrar(s,J,k):
    m = 3**k
    tabla = construir()
    inicio = (2,4,4537745%m)
    bandas = {inicio:(1140,1141)}
    cola = deque([inicio])
    salidas = {}
    while cola:
        clave = cola.popleft()
        z,c,t = clave
        for j,d,u,v,a in hijos(z,c,*bandas[clave]):
            if tapado(tabla,j,d,u,v):
                continue
            w = (3**a*t+a)*((m+1)//2)%m
            assert paso(t+m*((t-a)%2))%m==w
            fin = terminal(s,w,v)
            salidas[clave,a] = w,u,fin
            if fin:
                continue
            assert d>0 and j<=4
            nuevo = (j,d,w)
            l,r = bandas.get(nuevo,(4251,0))
            if u<l or r<v:
                bandas[nuevo] = min(l,u),max(r,v)
                cola.append(nuevo)
    total = sum(comprobar(m,t,u,a,s,J) for (_,a),(t,u,fin) in salidas.items() if not fin)
    print('Presupuestos, módulo, filas, aristas, nodos inversos',s,J,m,len(bandas),len(salidas),total)
    print('Aristas por parada, cero si sigue',sorted(Counter(f for _,_,f in salidas.values()).items()))
    return bandas


def inicio():
    x,p,total = 1989627,0,0
    for i in range(1,22):
        a = x%2
        x,p = paso(x),p+a
        J = 6 if i in (1,4) else max(15,i)
        total += comprobar(3**p,x,(500*3**p)>>i,a,0,J)
    assert (x,p)==(4537745,14)
    print('21 primeras fechas, nodos inversos',total)


def generar(salida):
    inicio()
    lineas = ['/- Generado por control_capas.py. -/', 'import CortaInversa', 'namespace Franjas.Capas']
    for s,J,k in [(1,3,4),(5,15,8)]:
        bandas = encerrar(s,J,k)
        lineas.append(f'def filas{s} : List Casilla := [')
        lineas.append(',\n'.join(f'  ⟨{z},{c},{t},({l},{r}),0⟩'
                       for (z,c,t),(l,r) in sorted(bandas.items()))+']')
    lineas.append('end Franjas.Capas')
    salida.write_text('\n'.join(lineas)+'\n',encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    generar(parser.parse_args().salida)
