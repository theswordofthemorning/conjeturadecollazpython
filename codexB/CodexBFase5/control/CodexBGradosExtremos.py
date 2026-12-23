"""Máximo de entradas por viajero. Dos búsquedas completas más un filtro exacto.

Ejecutar sin opciones para repetir ambas. Con --consultar se decide
si el viajero indicado tiene el grado máximo, sin enumerar otros padres.
"""
import argparse
import csv
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import io
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

AQUI = Path(__file__).resolve().parent
R = runpy.run_path(str(AQUI / 'CodexBRelevos.py'))
M, W, P, T, traza, entradas = (R[k] for k in ('M', 'W', 'P', 'T', 'traza', 'entradas'))
assert __debug__


def motor(nombre):
    with TemporaryDirectory(prefix='CodexB-R132-') as tmp:
        exe = Path(tmp) / 'cuenta'
        subprocess.run(['g++', '-std=c++17', '-Wall', '-Wextra', '-Werror', '-O3',
                        str(AQUI / (nombre + '.cpp')), '-o', str(exe)], check=True)
        t = subprocess.run([str(exe), str(R['FUENTE'])], check=True, capture_output=True, text=True)
    filas = list(csv.reader(io.StringIO(t.stdout)))
    assert filas[0] == ['r', 'i', 'g', 't', 's', 'p']
    return sorted(tuple(map(int, fila)) for fila in filas[1:]), t.stderr


def primera(x, d):
    """Cuenta preimágenes que no vienen por el tramo. Se detiene al primer 35."""
    v = x
    g = 0
    anterior = None
    for i in range(d+1):
        inv = [2*v]
        if v%3 == 2:
            inv.append((2*v-1)//3)
        for a in inv:
            if a != anterior and a%3:
                g += 1
        # El caso de fecha 1 y origen múltiplo de 3 ya se contó por la rama par.
        if g == 35:
            return i
        anterior, v = v, T(v)
    raise AssertionError((x,d))


def tempranas(z, p):
    """Cubre todos los n con una llegada de fecha <16, usando el avance del padre."""
    marcados = bytearray(65536)
    for r in W:
        g, q = r, 0
        for j in range(16):
            assert p >= q and z >= g
            b, resto = divmod(z-g,3**(q+2))
            if not resto:
                k = 2**(16-j)
                a = -b*pow(3**(p-q),-1,k)%k
                u, f = divmod(b+a*3**(p-q), k)
                assert not f and traza(P(r,u),j) == (z+3**(p+2)*a, q)
                marcados[a::k] = bytes([1])*(65536//k)
            q += g%2
            g = T(g)
    while len(marcados)>1:
        h = len(marcados)//2
        if marcados[:h] != marcados[h:]:
            break
        marcados = marcados[:h]
    return bytes(1-a for a in marcados)


def tardias(r, t, d, z, p):
    """Comprueba todos los n por tritos. Cada q<=d pide a lo sumo d-p tritos más.
    A igualdad de fecha d y peso p, los dos orígenes se desplazan por igual.
    """
    for n in range(3**(d-p)):
        x = P(r,t+2**(d-16)*n)
        v = z+3**(p+2)*n
        assert traza(x,d) == (v,p)
        # El salto de 16 deja un módulo puramente ternario.
        ofertas = [(j,-traza(y,j)[1],y) for j,y in entradas(v,16,d)]
        assert min(ofertas) == (d,-p,x), (x,n,min(ofertas))


@lru_cache(None)
def comprueba(r, t, d):
    x = P(r,t)
    z,p = traza(x,d)
    assert z < 3**(p+2) and r in W and t < 2**(d-16)
    ok = tempranas(z,p)
    if any(ok):
        tardias(r,t,d,z,p)
    return ok


def candidatos(filas):
    # Los dos motores recorren todas las fechas que podrían dar grado >=35.
    # Si una fila reitera el mismo 35, sólo se necesita su primera fecha.
    assert filas and max(row[2] for row in filas) == 35
    primeros = set()
    for r,d,g,t,s,p in filas:
        x = P(r,t)
        assert s == 1 << (d-16) and t<s and traza(x,d)[1] == p
        j = primera(x,d)
        assert 16 <= j <= d
        primeros.add((r,t%2**(j-16),j))
    return sorted(primeros)


def detalle(lista):
    elegibles = {}
    for r,t,d in lista:
        ok = comprueba(r,t,d)
        print('P',r,'índice',t,'bits',d-16,'fecha',d,'admitidos',sum(ok),'de',len(ok))
        if any(ok):
            elegibles[r,t,d] = ok
    # Las dos condiciones de cierre se cotejan mediante una sola traslación.
    for d in sorted({k[2] for k in elegibles}):
        (a,u,_),(b,v,_) = sorted(k for k in elegibles if k[2] == d)
        A,B = elegibles[a,u,d],elegibles[b,v,d]
        assert a == 327679 and b == 524287 and len(A) == len(B)
        K = len(A)
        z,p = traza(P(a,u),d)
        y,q = traza(P(b,v),d)
        assert p == q
        desfase = ((y-z)*pow(3**(p+2),-1,K))%K
        assert B == A[desfase:] + A[:desfase]
        print('Fecha',d,'el segundo se lee en el primero con n +',desfase,'módulo',K)
        print('Residuos del primero',*(i for i,c in enumerate(A) if c))
        print('Residuos del segundo',*(i for i,c in enumerate(B) if c))
        print('Huella binaria del primero',sha256(A).hexdigest())
    for r in sorted({r for r,_,_ in elegibles}):
        grupos = [(t,d,ok) for (a,t,d),ok in elegibles.items() if a == r]
        assert len(grupos)==2 and (grupos[0][0]-grupos[1][0])%2**(min(d for _,d,_ in grupos)-16)
        medida = sum(Fraction(sum(ok),len(ok)*2**(d-16)) for _,d,ok in grupos)
        print('En el padre',r,'proporción exacta de grado 35',medida)

    amplitud = max(2**(d-16)*len(ok) for (_,_,d),ok in elegibles.items())
    salto = pow(3,-1,amplitud)
    print('Segundo en el primero, índice t +',salto,'módulo',amplitud)
    total = 0
    for d in sorted({k[2] for k in elegibles}):
        (a,u,_),(b,v,_) = sorted(k for k in elegibles if k[2] == d)
        A, B = elegibles[a,u,d], elegibles[b,v,d]
        s = 2**(d-16)
        size = len(A)*s
        assert all(B[i]==A[((v+i*s+salto-u)%size)//s] and (v+i*s+salto-u)%s == 0
                   for i in range(len(A)))
        total += (sum(A)+sum(B))*(amplitud//size)
    assert 3*salto%amplitud==1 and total==292
    print('Clases a igual profundidad por cada padre',total//2,'de',amplitud)
    return elegibles


def bloques():
    a, info = motor('CodexBGradosExtremos')
    b, aux = motor('CodexBContrasteExtremos')
    assert a == b and len(set(a)) == len(a)
    lineas = [tuple(map(int, s.split())) for s in info.splitlines()]
    assert [t[0] for t in lineas] == list(range(16,45))
    print('Primer motor. Fecha, prefijos, cota alcanzada, eliminados, restantes')
    print(info, end='')
    print('Segundo motor.',aux.strip())
    print('Mismas filas restantes',len(b))
    for v in a:
        print(*v)
    return candidatos(a)


def principal():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--consultar', type=int, metavar='VIAJERO')
    a = parser.parse_args()
    if a.consultar is None:
        detalle(bloques())
    else:
        t,r = divmod(a.consultar,M)
        if a.consultar <= 0 or r not in W:
            parser.error('El argumento debe pertenecer a los 6800 padres')
        for padre,b,d in [(327679,406667,37),(327679,5571027,39),
                          (524287,1804768,37),(524287,2774824,39)]:
            n,e = divmod(t-b,1 << (d-16))
            if r == padre and not e:
                ok = comprueba(r,b,d)
                if ok[n%len(ok)]:
                    print('Grado 35',r,t,'primera fecha',d,'índice restante',n)
                    return
        print('Grado menor que 35',r,t)


if __name__ == '__main__':
    principal()
