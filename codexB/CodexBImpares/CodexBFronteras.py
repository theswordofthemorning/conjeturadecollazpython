"""Codex B. Revisar los máximos firmados y los tres histogramas positivos."""
from argparse import ArgumentParser
from csv import reader, writer
from pathlib import Path


def filas(p):
    with p.open(encoding='utf-8') as entrada:
        datos = reader(entrada)
        next(datos)
        return [tuple(map(int, f)) for f in datos]


def ver_primera(u, impares, pares):
    p = 0
    for _ in range(impares+pares):
        assert u > 1
        p += u % 2
        u = (3*u-1)//2 if u % 2 else u//2
    assert u == 1 and p == impares


def minimo_B(q, s):
    def gana(b):
        return (2*q+1)*2**(6*(q+s)) < b**6 * 3**(6*q)
    a, b = 0, 100000001
    assert gana(b)
    while a+1 < b:
        m = (a+b)//2
        if gana(m):
            b = m
        else:
            a = m
    assert not gana(b-1) and gana(b)
    return b


def negativas(c, salida):
    f = filas(c/'CodexBExtremos.csv')
    assert len(f) == len(set((k,p) for k,p,_,_ in f)) == 2264
    assert sum(n for _,_,_,n in f) == 32697172
    for k,p,u,n in f:
        assert 0 <= k <= 153 and 1 <= u <= 100000000 and n >= 1
        ver_primera(u,p,k)
    with salida.open('x', newline='', encoding='utf-8') as a:
        w = writer(a, lineterminator='\n')
        w.writerow(['max_pares','max_impares','menor','pares_del_menor','cantidad_de_maximos','q','B'])
        for s in range(154):
            p = max(i for k,i,_,_ in f if k <= s)
            u,k = min((m,k) for k,i,m,_ in f if k <= s and i == p)
            h = sum(n for k,i,_,n in f if k <= s and i == p)
            q = p+1
            b = minimo_B(q,s)
            w.writerow([s,p,u,k,h,q,b])
            if s in (9,144,151,152,153):
                print('Presupuesto, máximo, testigo y comienzo de cola',s,p,u,b)
            if s == 153:
                assert (p,u,k,h,b) == (218,49577733,153,1,85904192)
            if s == 9:
                assert (p,u,k,h,b) == (5,69,9,2,69)
    for u in range(1,17500):
        z = u
        for _ in range(168):
            if z in (1,5,17):
                break
            z = (3*z-1)//2 if z % 2 else z//2
        assert z in (1,5,17)
    assert (2*240+1)*2**(6*(240+153)) < 17500**6*3**(6*240)


def positivas(c):
    for q,b,p0,u0 in [(239,9371,210,6171),(224,4103433,224,3732423),(223,6155149,227,5649499)]:
        f = filas(c/f'CodexBPeso{q}.csv')
        assert 2**(q+153) <= b*3**q and (b-1)*3**q < 2**(q+153)
        assert sum(r[1] for r in f) == b-1
        assert sum(r[2] for r in f) == b//2
        assert len(set(r[0] for r in f)) == len(f)
        for p,n,i,x in f:
            assert n >= i >= 0 and n > 0
            if not i:
                assert x == 0
                continue
            assert 1 <= x < b and x % 2
            v,h = x,0
            for _ in range(q+153):
                h += v % 2
                v = ((3*v+1) if v%2 else v)//2
            assert h == p
            if x == 5649499:
                assert q == 223 and p == 227 and v == 80
        assert max(r[0] for r in f) == p0
        assert next(r[3] for r in f if r[0] == p0) == u0
        print('Positivo, longitud, máximo y menor impar',q,q+153,p0,u0)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('datos',type=Path)
    ap.add_argument('salida_nueva',type=Path)
    op = ap.parse_args()
    if not __debug__:
        ap.error('Se necesitan las aserciones.')
    negativas(op.datos,op.salida_nueva)
    positivas(op.datos)
