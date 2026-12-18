"""Un contacto en cero con código propio conservado tras 29/24 de la altura."""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, paso, hojas
from control_segunda_hoja import lectores
from control_seis_quintos import posicion, verificar_palabra, ventanas, v3
from reloj_terminales import recorrido


def comprobar(a, R):
    p, q = 509+1024*a, 143+288*a
    x, A = 81*p+20, 81*q+20
    s, t = 54*p+13, 2175+4374*a
    exigir(elegido(2*p+1) and elegido(2*q+1) and q<p, R)
    exigir(a%8==0 and hojas(x)=={s,t} and t in hojas(A), R)
    exigir(marca(s)==2*p+1 and marca(t)>2*p+1, R)
    Y = x
    for _ in range(10):
        Y = paso(Y)
    exigir(Y+1==3264+6561*a and (Y+1)%2**(R+1)==2**R, R)
    exigir(3**R*((Y+1)//2**R)%4==3, R)
    return p, q, x, s, t


def auditar(a, R, H, extra, h, prevista):
    p, q, x, s, t = comprobar(a, R)
    y = x
    visitas = []
    for i in range(H+extra+5):
        if i==H+extra:
            exigir(y%16==11, H)
        if i==h:
            exigir(y==prevista, H)
        if i>=2 and y%27==20:
            r = v3(4*y+1)-1
            v = ((4*y+1)//3**(r+1))*2**r-1
            exigir(v in (s,t) or v>s, i)
            visitas.append(v)
        y = paso(y)
    exigir(visitas[:2]==[s,t], R)
    lista = recorrido(x,H)[0]
    exigir(min(map(marca,lista))==2*p+1, H)
    exigir(recorrido(x,0)[0]==[s,t] and t in recorrido(81*q+20,0)[0], H)
    return len(visitas),len(lista)


def buscar(h, c, semilla, intentos, archivo):
    H = 29*h//24+c
    C = H-h
    b = (C+999)//1000
    L = C+b
    l = L-28
    J = (171*L+49)//50
    k = J+l
    R = h-12-k
    exigir(R>=10 and l>=3000 and b>=4, (R,l))
    inicio = 2**(h-10)
    periodo = 2**(R+2)
    a0 = inicio+((2**R*pow(3,1-R,4)-3264)*pow(6561,-1,periodo)-inicio)%periodo
    u = (3264+6561*a0)//2**R
    Z = (3**(R+1)*u-1)//4
    W = l//2
    d = 3**(R+9)
    generador = Random(semilla)
    for extremo in (0,1):
        j = posicion(L,J,W,k,R+4,extremo)
        z = J-j
        for intento in range(1,intentos+1):
            centro = [0,1]
            for _ in range((l-6)//2):
                bit = generador.getrandbits(1)
                centro.extend((bit,1-bit))
            centro += [0]*(l%2)+[1,1,0,0]
            datos = verificar_palabra(centro,True)
            if datos is None:
                continue
            w,A = datos
            exigir(w==W,w)
            suma = (3**j-2**j)*3**(W+z)+2**j*A*3**z+2**(j+l)*(3**z-2**z)
            f = 3**(W+J)
            n = -(Z*f+suma)*pow(f*d,-1,2**k) % 2**k
            X,r = divmod((Z+d*n)*f+suma,2**k)
            exigir(r==0,h)
            y = X % 2**L
            cola = []
            for _ in range(L):
                cola.append(y%2)
                y = paso(y)
            extra = next((i for i in range(0,b-3,4) if cola[C+i:C+i+4]==[1,1,0,1]),None)
            if extra is None or not ventanas(cola,l//100,True):
                continue
            a = a0+periodo*n
            p = 509+1024*a
            exigir(p.bit_length()==h+1,h)
            visitas,cuenta = auditar(a,R,H,extra,h,X)
            print(h,c,j,z,extra,hex(p),file=archivo,flush=True)
            print('contacto',h,H,R,j,z,intento,extra,visitas,cuenta,
                  sha256(hex(p).encode()).hexdigest(),flush=True)
            break
        else:
            raise ArithmeticError((h,c,extremo,intentos))


def contrastar(tope):
    comprobar(0, 6)
    cantidad = [0, 0]
    for p in range(3, tope, 8):
        unica, = hojas(81*p+20)
        exigir(unica in (27*p+6, 54*p+13), p)
        otros, _ = lectores(p, unica, 0)
        exigir(otros == {2*p+1: 0}, p)
        cantidad[int(unica==54*p+13)] += 1
    print('aislados', tope, *cantidad, flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tope', type=int, required=True)
    parser.add_argument('--altura', type=int, required=True)
    parser.add_argument('--adicional', type=int, required=True)
    parser.add_argument('--semilla', type=int, required=True)
    parser.add_argument('--intentos', type=int, required=True)
    parser.add_argument('--origenes', type=Path, required=True)
    args = parser.parse_args()
    exigir(args.adicional>=0 and args.intentos>0 and args.altura>=1 and args.tope>=4,args)
    contrastar(args.tope)
    with args.origenes.open('w') as archivo:
        buscar(args.altura,args.adicional,args.semilla,args.intentos,archivo)
