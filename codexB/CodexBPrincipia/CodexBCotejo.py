"""Codex B. Recuento de fuentes y control independiente de parámetros públicos de Principia."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import comb,log2
from datetime import datetime, timezone
import json


def tabla(p):
    notas=[json.loads(x.read_text()) for x in (p/'notas').glob('n-*.json')]
    archivos=json.loads((p/'indice/archivos_vivos.json').read_text())['files']
    assert len({f['path'] for f in archivos})==len(archivos)
    usuarios={t['author'] for t in notas}
    lean={a.get('author') for a in archivos if a['path'].endswith('.lean')}-{None}
    ind={a['path']:a['sha'] for a in archivos}
    copias=[x for x in (p/'lean_vivo').rglob('*.lean')]
    hechas=sum(ind.get(str(x.relative_to(p/'lean_vivo')))==sha256(x.read_bytes()).hexdigest() for x in copias)
    print('Notas',len(notas),'autores',len(usuarios),'última fecha',datetime.fromtimestamp(max(t['created_at']for t in notas)/1000,timezone.utc))
    print('Índice',len(archivos),Counter(Path(v).suffix for v in ind),'autores Lean',len(lean),'unión',len(usuarios|lean))
    print('Lean locales',len(copias),'SHA256 coincide con índice',hechas)
    for x in copias:
        r=str(x.relative_to(p/'lean_vivo'))
        if ind.get(r)!=sha256(x.read_bytes()).hexdigest():print('Diferencia con el índice',r)
    print('Notas por autor' ,Counter(t['author'] for t in notas).most_common(5))


def atajo(a):
    return a//2 if a%2==0 else (3*a+1)//2


def estimaciones():
    # n-23b83234f1. La combinación de la cota geométrica y la inclinación.
    assert 2*49**35 <= 50**35
    assert 3**11*25**18 < 49**18
    assert 125**18 < 49**18*3**11*2**7
    for k in range(1,451):
        z=sum(min(comb(k,j),3**j) for j in range(k+1))
        assert 2*z*25**k<=5*49**k
    print('Primer retorno, inclinación verificada y S(k) comprobado para 1 a 450')
    assert F(169)-F(100,35)<F(1663,10)<168-F(8,5)
    assert 3**100 *2**2 <2**168
    # n-f185cbae76. Llegada a {1,2} y restricción del número de impares.
    R=0;r=0
    for x in range(1,65536):
        a=x;l=0
        while a>2:
            a=atajo(a);l+=1
            assert l<=213
        if l>R:r,R=x,l
    print('Hasta 65535, mayor tiempo a {1,2}',R,'primer máximo',r)
    assert 3**1024*2**16<2**1641 and 400+620<1024
    assert 3**5<2**8
    assert (65536*4-1)%9==0
    print('H, t≡',(-4*pow(9,-1,2**373))%2**373,'mod 2^373 para I≥322')
    # n-b38254db85, n-f1db7bbcd6. Una vuelta de la referencia y el precio.
    x=-17;s=0;f=[]
    for j in range(11):
        f.append(-x);s+=x%2;x=atajo(x)
    assert (x,s)==(-17,7)
    print('J, vuelta',f,'impares',s)
    print('Kt(v)/(C(v)+17)',F(4608*257,2**27))
    for a in range(9):
        x=2**78*a-17
        if a%3==0:continue
        r=x%589824
        print('v/2048 mod 9',a,'v mod 3',2048*a%3,'x mod 9',x%9,'r',r)
        if x%3==2:
            y=(2*x-1)//3
            assert 0<y<x and atajo(y)==x
    candidatos=[set() for i in range(7)]
    for d in range(1,7):
        candidatos[d].update((5,7,29))
        for p in range(1,d):
            for u in candidatos[p]:
                if 3*u>2**p:candidatos[d].add(3*u-2**p)
    print('Exponente mínimo en la salida de −5,−7',[(c,next(d for d in range(1,7) if c in candidatos[d]))for c in f if c%2])
    # n-f188d588c0. Sólo comparación de escala, ninguna aplicación de la ley.
    a=1-log2(3)/2
    L=log2(1007)+389*log2(6)
    print('log2(X), 389/log2(X), d, epsilon formal',*(f'{v:.12f}' for v in [L,389/L,a,389*a/L]))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('principia',type=Path)
    if not __debug__:p.error('se necesitan comprobaciones')
    tabla(p.parse_args().principia)
    estimaciones()
