"""Contraste de las clases triangulares y de la cola de palabras de Terras."""

import argparse
from collections import Counter
from math import comb

from cotejar_brecha import paso


TESTIGOS = (
    (1,122,21721318853294935909586588895675482095),
    (-1,330,13162362570331508471709247141051639914517215364646108474706784585471244619274624952755093742629554779),
)


def clase(signo, plazo, m):
    x, resto = divmod(m-signo,9)
    assert resto==0 and 0<x<m
    u,v=x,m
    pos_x,pos_m={x:0},{m:0}
    sx=sm=aditivo=0
    for j in range(1,plazo+1):
        impar=v%2
        if impar:
            aditivo=3*aditivo+2**(j-1)
        sx+=u%2
        sm+=impar
        u,v=paso(u),paso(v)
        assert 2**j*v == 3**sm*m+aditivo
        assert v>m and 3**sm>2**j
        if j<plazo:
            assert u!=v and v not in pos_x and u not in pos_m
        pos_x.setdefault(u,j)
        pos_m.setdefault(v,j)
    assert u==v and sx==sm+2 and 0<x<=2**plazo
    assert m%2**plazo == (-aditivo*pow(3**sm,-1,2**plazo))%2**plazo
    print("signo",signo,"plazo",plazo,"m",m,"X",x,"impares",sm,"valor común",v)
    # Representantes de la clase y un presupuesto adicional de pasos impares.
    for q in (1,3,59):
        a=x+q*2**plazo
        h=9*a+signo
        z=h
        for _ in range(plazo):
            a,z=paso(a),paso(z)
            assert z>h
        assert a==z
    for j in range(plazo+1,plazo+1001):
        v=paso(v)
        if v<m:
            print("primer descenso del representante",j,v)
            return
    raise AssertionError("Descenso del representante fuera del alcance de revisión")


def palabras(plazo):
    # Dos identidades distintas: prefijos sobre la barrera y Sparre Andersen.
    vivos=Counter({0:1})
    d=[1]
    un_paso=[0]
    for j in range(1,plazo+1):
        vivos=Counter({s:vivos[s]+vivos[s-1] for s in range(j+1) if 3**s>2**j})
        un_paso.append(sum(comb(j,s) for s in range(j+1) if 3**s>2**j))
        total,resto=divmod(sum(un_paso[k]*d[j-k] for k in range(1,j+1)),j)
        assert resto==0 and sum(vivos.values())==total
        d.append(total)
        if j in (32,37,122,330):
            print("palabras supervivientes",j,total)
    return d


def ventanas(d):
    # En una octava se ve cada clase binaria una vez. Verificamos directamente
    # la barrera 1/2 y la protección de los múltiplos de tres.
    for t in (8,10,12,14):
        if t+2 >= len(d):
            continue
        y = 2**t
        vivos = protegidos = reales = 0
        for m in range(y,2*y):
            x = m
            s = 0
            fuerte = debil = sin_descenso = True
            for j in range(1,t+1):
                s += x%2
                x = paso(x)
                fuerte &= 3**s >= 2**j
                debil &= 2*3**s >= 2**j
                sin_descenso &= x >= m
            if sin_descenso:
                assert debil
            if fuerte:
                assert sin_descenso
            vivos += fuerte
            protegidos += fuerte and m%3 == 0
            reales += sin_descenso
        assert vivos==d[t] and 0<protegidos<=reales<=d[t+2]<=4*d[t]
        print("octava",y,"t",t,"protegidos por 3",protegidos,"sin descenso real",reales)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plazo-palabras",required=True,type=int)
    args=p.parse_args()
    if args.plazo_palabras<0:
        p.error("El plazo debe ser no negativo.")
    for testigo in TESTIGOS:
        clase(*testigo)
    ventanas(palabras(args.plazo_palabras))
