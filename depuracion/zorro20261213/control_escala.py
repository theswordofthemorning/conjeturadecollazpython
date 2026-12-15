"""Contraste entero de las dos separaciones y del árbol de la fecha 72."""
from argparse import ArgumentParser
from collections import Counter

from control_franjas import construir, tapado
from control_reinicios import paso


def vecinas(H,G):
    # Extremos de Farey por mediantes. Se encierra la razón de la
    # potencia mayor a la menor en unidades de 2^-256. La transición
    # divide razones opuestas, en vez de cuadrar como en Lean.
    M = 1<<256
    a,b,l,r = 1,1,M*3//2,M*3//2
    c,d,u,v = 1,2,4*M//3,(4*M+2)//3
    pasos = 0
    while b+d<=H:
        assert a*d-b*c==1 and min(l,u)>M
        if l>v:
            a,b,l,r = a+c,b+d,(l*M)//v,(r*M+u-1)//u
        else:
            assert u>r
            c,d,u,v = c+a,d+b,(u*M)//r,(v*M+l-1)//l
        pasos += 1
    assert a*d-b*c==1 and b+d==H+1
    assert (min(l,u)-M)*G>=M
    print('Corte, factor G, pasos de mediantes, pares',H,G,pasos,(a,b),(c,d))
    print('Inverso entero superior del exceso de razón',(min(l,u)-1)//(min(l,u)-M))


def arbol():
    # Cálculo por ambas órbitas físicas con r y r+1. Para este control
    # no se usa la recurrencia de z,c de EscalaDatos ni se corta al
    # superar el objetivo 6*10^18. Así queda el mínimo de la envolvente.
    tabla = construir()
    x,y,p,q = 1989627,1989628,0,0
    for _ in range(21):
        p,q = p+x%2,q+y%2
        x,y = paso(x),paso(y)
    assert (x,y,p,q)==(4537745,1512583,14,13)
    capa = [(1989627,x,y,p,q)]
    cuenta = Counter()
    for i in range(21,73):
        sig = []
        vivos = []
        for r,x,y,p,q in capa:
            z = 1+p-q
            c = 3**max(0,z-1)*y-3**max(0,1-z)*x
            l = max(500,(500*3**p)>>i)
            u = min(1417 if z==0 else 4250,1+500*x//r)
            if x<r or u<l or tapado(tabla,z,c,l,u):
                cuenta['fuera'] += 1
                continue
            if x%3==2 and 2*x<=3*r:
                cuenta['visita'] += 1
                continue
            assert 0<=z<=4 and 0<c<=28
            vivos.append(r)
            for b in (0,1):
                v,w = x+b*3**p,y+b*3**q
                sig.append((r+(b<<i),paso(v),paso(w),p+v%2,q+w%2))
        if i in (21,28,40,48,56,64,68,71,72):
            print('Cifras, prefijos vivos, menor resto',i,len(vivos),min(vivos))
        capa = sig
    print('Fuera, visita de un paso',cuenta['fuera'],cuenta['visita'])
    assert len(vivos)==332 and min(vivos)==6048250374987340795


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta',type=int,choices=(148,1617916032),required=True)
    args = parser.parse_args()
    vecinas(148,500)
    assert (500+1)*72<3*1989627 and 500*32<1989627
    if args.hasta>148:
        arbol()
        vecinas(args.hasta,10**10)
        assert (10**10+1)*args.hasta<3*6*10**18 and 10**10*32<6*10**18
