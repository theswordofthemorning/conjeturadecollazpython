"""Mínimo de fechas de una copia a peso fijo. Dos búsquedas independientes.

Por defecto se ejecutan los dos cálculos para los doce casos. El barrido
más grande usa hasta 6 GiB, en un solo proceso. No usa ficheros externos
salvo los dos motores y la lista de los 6800 padres. Con --rapido sólo
repite los dos casos de Q=13. Salida en orden Q, impares.
"""
import argparse
import math
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

DIR = Path(__file__).resolve().parent
R = runpy.run_path(str(DIR / 'CodexBRelevos.py'))
W, G = R['W'], R['G']
assert __debug__
# Cotas tentativas para limitar la longitud de la enumeración de formas.
# El programa falla si el mínimo buscado las supera.
COTAS = {3: (1320, 2000, 2850, 4100, 6400, 9000),
         4: (440, 590, 784, 1030, 1350, 1800)}


def compila(tmp, nombre):
    exe = Path(tmp) / nombre
    subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                    str(DIR / ('CodexB' + nombre + '.cpp')), '-o', str(exe)], check=True)
    return str(exe)


def barrido(exe, q, r):
    B = COTAS[r][q-13]
    z = subprocess.run([exe,str(q),str(r),str(B)], text=True, stdout=subprocess.PIPE, check=True)
    head, costos, ejemplos = z.stdout.split('/')
    C = 3**(q+r-1)
    assert list(map(int, head.split())) == [q,r,B,C,math.comb(B-1,r-1)]
    costos = list(map(int,costos.split()))
    ejemplos = list(map(int,ejemplos.split()))
    assert len(costos)==len(ejemplos)==9
    residuos = {w%9 for w in W}
    assert residuos == {0,1,3,6,7}
    # Posiciones opuestas admitidas. La vuelta se comprueba con enteros.
    adm = {i for i in range(9) if (pow(4,-i,27)-1)//3 in residuos}
    assert adm == {0,2,3,6,8}
    L = max(costos[i] for i in adm)
    s = min(ejemplos[i] for i in adm if costos[i]==L)
    assert 0<=s<C and s%9 in adm and 0<L<=B
    return L,s


def testigo(q,r,L,s,U):
    """A la fecha L-1, fabrica un viajero de la clase que queda fuera."""
    C = 3**(q+r-1)
    assert U == (pow(4,-s,3*C)-1)//3
    a = min(w for w in W if G[w][1]+2==q)
    A = G[a][0]
    w = (U+3**(r-1)*A*pow(2,2-L,C))%C
    y = min(x for x in W if x%9==w%9)
    i = (w-y)//9*pow(65536,-1,C//9)%(C//9)
    assert (y+589824*i)%C==w
    return a,y,i


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rapido',action='store_true')
    args = p.parse_args()
    assert {p+2 for _,p in G.values()}==set(range(13,19))
    print('Q impares padres L posición U clases formas M A_origen padre_w t_w')
    with TemporaryDirectory(prefix='CodexB-Vueltas-') as tmp:
        f = compila(tmp,'BarridoDeCopias')
        g = compila(tmp,'ContrasteDeCopias')
        for q in range(13,14 if args.rapido else 19):
            for r in (3,4):
                L,s = barrido(f,q,r)
                z = subprocess.run([g],input=f'{q} {r} {L} {s}\n',stdout=subprocess.PIPE,
                                   text=True,check=True)
                d,e,h,k,U,N,M = map(int,z.stdout.split())
                assert (d,e,h,k)==(q,r,L,s) and M==math.comb(L-1,r-1)
                assert N==5*3**(q+r-3)
                print(q,r,sum(p+2==q for _,p in G.values()),L,s,U,N,M,3**(q+r-1),
                      *testigo(q,r,L,s,U),flush=True)


if __name__=='__main__':
    main()
