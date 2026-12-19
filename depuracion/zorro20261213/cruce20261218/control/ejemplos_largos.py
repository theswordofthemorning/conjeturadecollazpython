"""Ejemplos positivos largos. Se seleccionan por desnivel, sin inferencia estadística."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contraste_salon import atajo, fases, medir, originales, recorrido


def tabla(d):
    salida = []
    for r in range(1 << d):
        x = r
        p = 0
        for _ in range(d):
            p += x % 2
            x = atajo(x)
        salida.append((p, 3**p, x))
    return salida


def peso(x, k, d, saltos):
    q = 0
    while k >= d:
        p, m, r = saltos[x % len(saltos)]
        x = m*(x >> d)+r
        q += p
        k -= d
    for _ in range(k):
        q += x % 2
        x = atajo(x)
    return q


def comun(a,b):
    t = dict(zip(a[:a.index(1)+1], range(len(a))))
    for j,y in enumerate(b):
        if y in t:
            return t[y], j, y.bit_length()
    raise ValueError("no hay reunión")


def valuaciones(xs, sucesor):
    limite = len(xs)
    mas = []
    for x in xs:
        mejor = 0
        for g in sucesor:
            n = x-g
            mejor = max(mejor, (n & -n).bit_length()-1)
        mas.append(mejor)
    r = medir(xs,sucesor)
    assert r["suma_larga"] == max(min(n,limite-i) for i,n in enumerate(mas))
    m = j = 0
    while j<limite:
        j += mas[j]
        m += 1
    assert r["tramos"] == m
    for d in (6,12,16,20):
        marcas = [i for i,n in enumerate(mas) if min(n,limite-i)>=d]
        total = len({j for i in marcas for j in range(i,min(limite,i+mas[i]))})
        if d<=12:
            assert r["union"+str(d)] == total
        r["union"+str(d)] = total
    return r


def probar(familia, bits, m, op, saltos):
    t = (1<<bits) + isqrt(m << (2*bits)) % (1<<bits)
    x,y,extra = originales(familia,t)
    k = x.bit_length()-1
    p = peso(x,k,op.salto,saltos)
    q = peso(y,k,op.salto,saltos)
    g = abs(p-q-extra)
    if g<=op.B:
        return False
    a,ba,ta = recorrido(x,k,op.limite)
    b,bb,tb = recorrido(y,k,op.limite)
    assert a[k] > b[k]*3**op.B or b[k] > a[k]*3**op.B
    i,j,h = comun(a,b)
    assert max(i,j) > k
    ga = -extra
    inicio = 0
    for u in range(k):
        if abs(ga)<=op.B:
            inicio = u+1
        ga += a[u] % 2 - b[u] % 2
    assert abs(ga) == g
    for lado,(xs,baja,llega,pc) in enumerate(((a,ba,ta,p),(b,bb,tb,q))):
        antes = valuaciones(xs[:k],fases())
        assert pc == antes["impares"]
        despues = valuaciones(xs[k:2*k],fases())
        for nombre,r in (("antes",antes),("despues",despues)):
            print(familia,bits,m,k,g,inicio,i,j,h,lado,baja,llega,nombre,r["impares"],r["tramos"],
                  r["suma_larga"],r["union6"],r["union12"],r["union16"],r["union20"],sep=",")
    return True


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, nargs="+", required=True)
    p.add_argument("--salto", type=int, required=True)
    p.add_argument("--B", type=int, required=True)
    p.add_argument("--ensayos", type=int, required=True)
    p.add_argument("--limite", type=int, required=True)
    op = p.parse_args()
    assert 1<=op.salto<=16 and op.B>=0 and min(op.bits)>=16
    saltos = tabla(op.salto)
    print("familia,bits_t,m,K,desnivel,inicio_final,reunion_x,reunion_y,bits_encuentro,lado,"
          "baja,llega,ventana,impares,tramos,maxima,union6,union12,union16,union20")
    for bits in op.bits:
        for familia in ("centro0","centro8","fila19","piloto"):
            for m in range(2,op.ensayos+2):
                if isqrt(m)**2!=m and probar(familia,bits,m,op,saltos):
                    break
            else:
                raise ValueError((familia,bits,op.ensayos))
