"""Ponderación por las paridades físicas de las citas altas desde 46."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import csv


def filas(ruta):
    with ruta.open() as f:
        entrada = csv.reader(f)
        next(entrada)
        for fila in entrada:
            yield tuple(map(int,fila))


def longitud(w,z,s):
    y = Fraction(3**w,2**46)
    bits = []
    for b in ([1,1,0] if z else [])+[s]:
        bits.append(b)
        y = y*(3 if b else 1)/2
        assert y>1
    while y>2:
        bits.append(0)
        y /= 2
    assert 1<y<2
    return bits


def realizar(x,bits):
    for b in bits:
        assert x%2==b
        x = (3*x+1)//2 if b else x//2
    return x


def prolongar(z,bits):
    # Sitio de entrada y=z+1+3*t, t natural. Alargar de un bit en uno.
    t = 0
    for h,b in enumerate(bits):
        y = realizar(z+1+3*t,bits[:h])
        if y%2!=b:
            t += 2**h
    return t


def medir(w,z,s):
    bits = longitud(w,z,s)
    partes = []
    estados = []
    for p in (4,5,6):
        todo = bits+[1]*p+[0,0]
        t = prolongar(z,todo)
        estados.append(t)
        for i in (0,1):
            y = z+1+3*(t+i*(1<<len(todo)))
            x = realizar(y,bits)
            fin = realizar(y,todo)
            assert (x+1)%2**(p+1)==2**p
            assert realizar(x//2,[1]*(p-1)+[0,1])==fin
            while y%3==2:
                y = (3*y+1)//2 if y%2 else y//2
            assert y%3==1 and y%2==s
        partes.append(Fraction(1,1<<len(todo)))
    for k,r in enumerate(estados):
        assert all((r-u)%2**(len(bits)+k+5) for u in estados[k+1:])
    razon = partes[1]/partes[0]
    assert razon == partes[2]/partes[1] == Fraction(1,2)
    # Densidad en el parámetro original, condicionada al signo a partir de 46.
    cuota = partes[0]/(1-razon)/Fraction(1,2)
    assert cuota*3**w*432 > 2**46
    return len(bits),cuota


def verificar(original, llegada, descuento, grupos):
    m = {(w,s,c):n for w,c,s,n in filas(original)}
    fisico = defaultdict(int)
    for c,s,w,b,z,u,v in filas(llegada):
        if m[w,s,c]:
            fisico[w+b,z,u] += v*m[w,s,c]
    desc = {(w,z,u):v for w,z,u,v in filas(descuento)}
    por_estado = {(w,z,s):(n,k,d,e) for w,z,s,n,k,d,e in filas(grupos)}
    assert len(fisico)==len(por_estado)==62
    assert desc.keys() <= fisico.keys()
    restante = Fraction(0)
    aporte = Fraction(0)
    for clave,r in sorted(fisico.items()):
        w,z,s = clave
        k = desc.get(clave,0)
        e,q = medir(*clave)
        assert por_estado[clave]==(r,k,e-1-3*z,e)
        assert r>k
        restante += (r-k)*(1-q)
        aporte += (r-k)*q
    N = 9*2**46*2*3**14
    anterior = Fraction(5942576603,14136003922769290985472)
    global_ = 1-restante/N+anterior
    assert global_ == Fraction(242633113530580052518345372469431,242854698177687258142839404494848)
    print("Grupos netos",len(fisico))
    print("Ganancia global", aporte/N)
    print("Piso conjunto",global_)
    print("Entre los padres",1-(1-global_)*Fraction(589824,6800))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("original","llegada","descuento","grupos"):
        p.add_argument("--"+nombre,type=Path,required=True)
    verificar(**vars(p.parse_args()))
